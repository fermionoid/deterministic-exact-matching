"""Deterministic covers of small linkages by products of vertex sets.

A profile lists the images of a bounded family of single-terminal cuts.
For a tuple its minimum union size can only go down under a hash. A hash
injective on the joint support preserves every subtuple rank exactly.
See cut-covers.md for the argument and scope.
"""
from dataclasses import dataclass
from itertools import combinations

from gammoid import Gammoid
from span_flow import matching


def _minimal(cuts):
    """Canonical list. Supersets cannot improve a minimum union."""
    out = []
    for cut in sorted(set(map(frozenset, cuts)), key=lambda x: (len(x), sorted(x))):
        if not any(a <= cut for a in out):
            out.append(cut)
    return tuple(out)


def single_cuts(network, v, budget):
    """Growth search using just one initial terminal and no tuple enumeration."""
    if type(budget) is not int or budget < 1:
        raise ValueError("the rank budget must be positive")
    first = network.boundary((v,))
    if len(first) < 1:
        return (frozenset(),)
    visited = set()
    pending = [first]
    while pending:
        cut = pending.pop()
        if cut in visited:
            continue
        visited.add(cut)
        if len(cut)+1 < budget:
            for x in cut:
                if x in network.sources:
                    continue
                enlarged = network.boundary(set(cut) | network.predecessors[x])
                if len(enlarged) <= len(cut):
                    raise ArithmeticError("closure growth failed to raise rank")
                if len(enlarged) < budget:
                    pending.append(enlarged)
    return _minimal(visited)


def union_rank(profiles):
    """Smallest union, one set from every list. The empty tuple has rank zero."""
    possible = (frozenset(),)
    for profile in profiles:
        possible = _minimal(a | b for a in possible for b in profile)
    return min(map(len, possible))


def independent(profiles):
    """A safe affirmative test even with a noninjective hash."""
    # Each list contains an empty set or a singleton, so a rank loss on
    # any prefix can never be repaired by later positions.
    possible = (frozenset(),)
    total = len(profiles)
    for i, profile in enumerate(profiles, 1):
        more = set()
        for a in possible:
            for b in profile:
                merged = a | b
                if len(merged) < i:
                    return False
                if len(merged) < total:
                    more.add(merged)
        if not more:
            return True
        possible = _minimal(more)
    return True


def bit_masks(universe, size):
    """Bit projections separating every set of at most size integers in range(universe)."""
    if min(universe, size) < 0:
        raise ValueError("negative cardinality")
    digits = max(0, universe-1).bit_length()
    for positions in combinations(range(digits), min(digits, max(0, size-1))):
        yield sum(1 << i for i in positions)


@dataclass(frozen=True)
class Partition:
    """Each class consists of all terminals sharing one hashed profile."""
    profiles: tuple
    classes: tuple

    def boxes(self, length):
        """Yield products of classes. Any transversal is linkable in any order."""
        if length < 0:
            raise ValueError("negative linkage size")
        for indices in combinations(range(len(self.profiles)), length):
            if independent(tuple(self.profiles[i] for i in indices)):
                yield tuple(self.classes[i] for i in indices)


class CutCover:
    """Compute the menu once per terminal. Only ranks through budget are promised."""
    def __init__(self, network, terminals, budget):
        if type(budget) is not int or budget < 1:
            raise ValueError("a positive integer budget is required")
        self.budget = budget
        self.terminals = tuple(sorted(set(terminals)))
        self.menus = {v: single_cuts(network, v, budget) for v in self.terminals}
        support = sorted({x for menu in self.menus.values() for cut in menu for x in cut})
        self.index = {x: i for i, x in enumerate(support)}
        self.width = max((len(set().union(*m)) for m in self.menus.values()), default=0)

    def hashed(self, mask):
        result = {}
        for v, menu in self.menus.items():
            result[v] = _minimal(frozenset(self.index[x] & mask for x in cut) for cut in menu)
        return result

    def partition(self, mask):
        groups = {}
        for v, profile in self.hashed(mask).items():
            if profile[0]:
                groups.setdefault(profile, []).append(v)
        return Partition(tuple(groups), tuple(map(tuple, groups.values())))

    def partitions(self, support_count):
        """Enough hashes for the menus of support_count named terminals.

        The support count may exceed the rank budget when several linkage
        queries must be correct at once on one union of terminals.
        """
        if type(support_count) is not int or support_count < 0:
            raise ValueError("invalid support count")
        for mask in bit_masks(len(self.index), self.width*support_count):
            yield self.partition(mask)

    def boxes(self, length):
        if type(length) is not int or not 0 <= length <= self.budget:
            raise ValueError("outside the rank budget")
        if not length:
            yield ()
            return
        if length == 1:
            # All reachable vertices can occupy a single free slot.
            active = tuple(v for v in self.terminals if self.menus[v][0])
            if active:
                yield (active,)
            return
        for partition in self.partitions(length):
            yield from partition.boxes(length)


def assignment_network(size, by_column, ports=()):
    """Free rows after matching every column, optionally assigned to port sinks.

    Rows are in range(size). Each entry of by_column lists the neighboring
    rows of one mandatory column. Port j is a new optional column at size+j.
    Return None if the mandatory columns cannot be saturated.
    """
    if type(size) is not int or size < 0:
        raise ValueError("invalid row count")
    by_column = tuple(tuple(sorted(set(x))) for x in by_column)
    ports = tuple(tuple(sorted(set(x))) for x in ports)
    for items in (by_column, ports):
        if any(type(v) is not int or not 0 <= v < size for col in items for v in col):
            raise ValueError("illegal row index")
    assigned, used = matching(range(len(by_column)), dict(enumerate(by_column)))
    if len(assigned) != len(by_column):
        return None
    arcs = [(x, assigned[i]) for i, col in enumerate(by_column)
            for x in col if x != assigned[i]]
    arcs.extend((x, size+i) for i, col in enumerate(ports) for x in col)
    return Gammoid(size+len(ports), arcs, set(range(size))-set(used))
