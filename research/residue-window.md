# Correcting a red count with two sets of alternating cycles

> **Research draft · Awaiting independent review**
>
> This is a follow-up to [the first bipartite bound](short-cycles.md) on [Chao Xu's Problem 1](https://chaoxu.prof/pages/open-problems.html). The polynomial-time question remains open. No priority claim is made.

[Sharper pin count and arithmetic](residue_window.py) · [Decoder](short_cycles.py) · [Checks](verify_window.py)

## 1. Statement

On bipartite graphs with $n$ rows and $n$ columns the same decoder as in [the earlier draft](short-cycles.md#7-algorithm-and-running-time) can list one perfect matching per attainable red count in time

$$2^{O(n^{2/3}\log^{8/3}(2n))}\operatorname{poly}(n+|E|).$$

The proof uses a set of early, order-improving cycles to pay for an interval of multiples of an integer $d$. A second collection, entirely in the suffix, aligns the residues. The two collections are used to derive a contradiction. When the algorithm recovers the correct matching, none of those cycles has to be flipped.

As before, fix an attainable count $t$ and let $M$ be the lexicographically first matching at $t$. A pin specifies one edge of $M$ and removes its endpoints. All gains are from this matching unless indicated. Contract its edges, so a nonmatching edge from row $i$ to the column of $j$ gives a directed arc $i\to j$ with gain in $\{-1,0,1\}$. Each simple directed cycle is an alternating switch. Parallel choices can produce loops.

## 2. An elementary interval of subset sums

For an integer $p\ge1$ take a multiset of

$$h=64p\lceil\log_2(2p)\rceil$$

positive integers at most $p$. There is an integer $1\le d\le p$ and a multiple $W$ of $d$ with

$$16pd\le W\le17p^2$$

such that **every multiple of $d$ in $[W-8pd,W+8pd]$ is a subset sum**.

List the distinct values $x_i$ in order of decreasing multiplicity $f_i$. For some $r$ one has $r f_r\ge34p$. Otherwise the total number of terms is less than $34p H_p$, where $H_p$ is the harmonic sum. Grouping indices in powers of two gives $H_p\le\lceil\log_2(2p)\rceil$. Set

$$
b=\lceil16p/r\rceil,\qquad v=\max_{i\le r} x_i,\qquad d=\gcd_{i\le r} x_i,\qquad W=b\sum_{i\le r}x_i.
$$

We have at least $2b$ copies of each of these $r$ values. Since $rd\le v\le p$ and $b\le17p/r$, the bounds on $W$ follow.

Work in the subgroup of multiples of $d$ modulo $v$. The $r$ residues of the chosen values are distinct and generate it. Use an undirected step of $+x_i$ or $-x_i$. On a shortest path, the translates of the $r$ residues by every third vertex are disjoint, as an intersection would shorten that path. Thus any residue can be realized by at most $3v/(dr)$ signed steps, and no step needs $v$.

For $|\Delta|\le8pd$ with $d\mid\Delta$, take such steps giving sum $z\equiv\Delta\pmod v$. They change each multiplicity by at most $3p/r$. The remaining number of signed copies of $v$ is bounded by

$$ |(\Delta-z)/v|\le8pd/v+3v/(dr)\le11p/r. $$

Starting at $b$ copies of each value permits all these adjustments. The result is the desired subset at $W+\Delta$.

## 3. Expanding components

Let $c\ge1$ be an integer and $L=\lceil\log_2(2n)\rceil$. We can impose the following property whenever needed on current allowed components of a graph from which matched pairs may be removed successively. As usual, discard edges belonging to no perfect matching. Write $m$ for the current number of matched pairs in one component.

$$ |N(U)|\ge |U|+|U|/c\qquad(0<|U|\le m/2) \tag{1}$$

is to hold for subsets of either shore. If it fails, pin the matching edges from outside $U$ to $N(U)$. They number $|N(U)|-|U|<|U|/c$. Now $U$ must use all the columns left in its neighborhood, or the analogous rows if $U$ is on the other side. In the allowed graph these matched pairs split away. Charge each of the $|U|$ surviving pairs at most $1/c$. Component sizes for these pairs at least halve and can never increase upon further pins or settlements. There are at most $nL/c$ such pins in total, even over many restorations of (1).

Put $D=2cL+1$ and $p=2D+1$. Two consequences of (1) will be used.

- **Directed diameter.** In the digraph contracted by any perfect matching of the component, a forward or backward ball including its starting vertex grows by a factor of at least $1+1/c$ while its size is at most half. This follows by taking the neighbors on the opposite shore and returning by the matching. Thus any two appropriate balls of radius $cL$ intersect, giving a path between any ordered pair within $2cL$ steps.
- **Augmentation.** For a matching leaving a row and column exposed in this component, grow forward from the free row and backward from the free column. If there is no augmentation yet, all its reached neighbors on the opposite side are matched. Their partners and the free vertex give the next ball. Both sides grow as above. Once both contain more than half a side, some edge of a perfect matching joins them. If that edge is outside the current matching, the two paths and the edge give an alternating walk. If it is matched, the two searches meet on that pair. Orient nonmatching edges from rows to columns and matching edges back. Removing repetitions gives an augmenting path with at most $D$ nonmatching edges.

In a component with this augmentation bound, any perfect matching can be changed to any other through perfect matchings whose successive costs differ by at most $2D+1$. For an alternating cycle use increasing prefixes of its new edges. Open each proper nonempty prefix by removing one more old edge than the number inserted, as in [the general argument](general-search.md#5-comparing-the-suffix-with-an-ordinary-optimum). Repair by an augmentation. Each repair changes the red count by at most $D$ in absolute value. Before repair, consecutive proper nonempty prefix costs differ by at most one. The jump from the empty prefix to the first uncorrected prefix can be as much as two when two old edges are removed, so for that jump use $D+2\le2D+1$ directly. For the last step only one edge is missing. A loop just changes one edge. Flip cycles and components in succession.

## 4. Reserving early cycles

Take disjoint order-improving cycles with at most $p$ rows greedily by their least row, pinning their rows. Stop at $h$ gains of the same sign or upon exhausting the choices. This costs at most $(2h-1)p$ pins. If we run out first, the entire order is the prefix. Otherwise let the prefix end at the least row of the last selection and let $\sigma$ be the common sign. By the same argument as [before](short-cycles.md#3-separating-the-two-objectives), no order-improving cycle of length at most $p$ touching the surviving prefix remains. The $h$ selected cycles of that sign have positive signed gains. Use Section 2 to obtain $d,W$.

Settle the remaining prefix rows in order, restoring (1) before each step. Any feasible preferred edge at the earliest remaining row closes by the diameter bound to an order-improving cycle with at most $D+1\le p$ rows. This is impossible. The prefix is therefore recovered by choosing first feasible edges. All later pins preserve these choices. In the exhaustion case we are done.

## 5. Reserving residues in the suffix

Work in $\mathbb Z/d\mathbb Z$ with signed gains. Start with the subset sums $S=\{0\}$. Restore (1), then try to find a simple directed cycle of length at most $p$ with gain $g$ for which

$$S\cup(S+g)\ne S.$$

If there is one, record the cycle, pin its rows, update $S$ to the union and repeat. Stop on failure. There are at most $d-1$ cycles, costing at most $(d-1)p$ pins. These switches are disjoint from one another and from the early cycles. Every element of $S$ has a realization by them with absolute signed cost at most $(d-1)p$.

Write $B=\{g:S+g=S\}$, the stabilizer subgroup. It lies inside $S$ since $0\in S$. **Every** remaining perfect matching differs from $M$ in signed cost by an element of $B$ modulo $d$. Indeed every simple directed cycle of length at most $p$ has gain in $B$ by the stopping rule. In an allowed component choose a root and paths $P_x$ from the root to $x$ and $Q_x$ back, both of length at most $D$. For an arc $x\to y$ the two walks

$$ P_x\,(x\to y)\,Q_y,\qquad P_y Q_y $$

have length at most $2D+1=p$. They decompose into short simple cycles. Subtracting their gains modulo $B$ shows that each arc gain is the difference of the two forward path gains modulo $B$. Summing around any cycle proves the assertion.

## 6. Forcing the remaining cost

Suppose ordinary minimization in the surviving suffix improves the signed cost of $M$ by at least $W$. Take the sequence of Section 3 to an optimum and stop at the first improvement $u\ge W$. We have

$$ W\le u\le W+p.$$

By Section 5, $u$ modulo $d$ belongs to $B$ and hence to $S$. Select the reserved suffix cycles with signed gain $z\equiv u\pmod d$, $|z|\le(d-1)p$. Then $u-z$ is a positive multiple of $d$ within $dp$ of $W$. Pay this difference with a nonempty subset of the early cycles from Section 2. The combined signed change is

$$-u+z+(u-z)=0.$$

This gives an actual matching of the original target weight. Although the early and reserved cycles were pinned for the decoder, we can flip them in this contradiction since the surviving suffix avoids those vertices. Its first change is on an early improving cycle, strictly before every suffix change. This contradicts the choice of $M$.

Thus the signed optimum gap is less than $W\le17p^2$. At most $17p^2$ further pins suffice by the [assignment dual argument](short-cycles.md#6-recovering-the-suffix-count). These need not preserve (1) or the congruence.

## 7. Bound

Choose $c=\lceil(n/L^2)^{1/3}\rceil$. The total number of pins is at most

$$
(2h-1)p+nL/c+(p-1)p+17p^2
=O(n^{2/3}L^{5/3}).
$$

Guessing all pins together, one prefix length and one sign now gives the claimed running time. The proof's searches for cycles and violations of (1) require no implementation by the decoder. They are used to show the existence of a trial.

The subgroup argument in Section 5 uses ordinary directed closed walks. A walk in the doubled representation of a general graph can use both orientations of a matched pair. Therefore the argument alone leaves the general-graph bound unchanged.
## 8. Internal checks and an example

Run `python3 -B verify_window.py` or append `--full`. The full checks include

- 296,100 requested sums across 2,036 multisets, using every nonempty set of denominations in $1,\ldots,p$ for $p\le10$ and repeating them sufficiently often for the displayed construction. The witness calculation is compared with a separate bitset of all subset sums.
- 82,958 simple directed cycles in 550 seeded graphs. Of these cycles 38,699 are longer than twice the measured diameter plus one. The test verifies the subgroup implication after saturation using a separate list of available switches. It does not assert the switches can be packed into the test graph.
- 4,112 partial assignments repaired by directed augmenting paths on 700 further graphs. All completed assignments are checked on the original edge list.

For the correction arithmetic take $p=9$ and 288 copies of six. This already meets the sufficient multiplicity in Section 2, even though the worst-case count $h$ is larger. We obtain $d=6$ and $W=864$. The later switches of gains two and two give residues $0,2,4$. A loss of 868 is offset by both later switches and 144 early ones. In the [test](verify_window.py) the loss comes from 107 switches of gain minus eight and two of gain minus six. The code builds both assignments on a graph with 2,610 rows, verifies the original count and checks the improvement in lexicographic order.

The [original decoder comparisons](short-cycles.md#8-internal-checks) were also rerun. These finite tests do not test the asymptotic bound itself.
