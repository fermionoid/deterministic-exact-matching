# Learning forbidden edge pairs from longer exchanges

**Research draft, awaiting independent review.** This extends the [minimum-price sign method](leading.md) for [Chao Xu's Exact Matching question](https://chaoxu.prof/pages/open-problems.html). The [solver](leading.py) works on the original red count. The [inference procedure](conflicts.py) never needs to guess a tuple of selected exceptional edges. [The lower bound](trade-barrier.md) shows why increasing the local radius alone does not solve the general problem. Developed with Codex for @fermionoid.

## 1. What changes

A perfect matching is a set of disjoint edges covering every vertex. The input is a loopless undirected graph with indexed red and blue edges and a prescribed red count. Secondary edge prices are integers of polynomial numerical spread. Call a perfect matching a **minimum** if it has the requested red count and least secondary price among such matchings.

In vertex order, write $x_e$ for the binary edge variables and $Q$ for the parity of crossing pairs of selected edges. A signed Pfaffian evaluation counts with signs $(-1)^{Q(x)}$. For the decision problem it suffices to express $Q$ correctly on every minimum. The algebraic reason is that these terms occupy the first nonempty price digit of an integer with a sufficiently large base. See [the evaluation proof](leading.md#3-one-sided-evaluations-and-a-two-sided-decision).

A four-cycle can directly exclude a **pair** of edges from a minimum. A six-cycle only excludes a **triple**. Deleting any one of its pairs without a further argument would be unsound. We infer pair exclusions by testing the implications of each pair, all at once with bit sets.

**Bound.** For fixed $w$, enumerate simple even cycles with at most $w$ vertices of degree greater than two. Use the rules below before the binary elimination. If the resulting polar rank is $\rho$, the cost of complete decision and witness recovery is

$$
2^\rho (n+m+C)^{O(1)} (1+\Delta)^{O(w)}
$$

for $n$ vertices, $m$ edges, maximum degree $\Delta$ and normalized maximum price $C$. Space is polynomial for fixed $w$. No term counts selected exceptional edges. The rank in this statement is a computed upper bound. In particular the solver is polynomial at rank zero. A nonzero test is always useful, and a capped computation that stops early on zero tests must say **unknown**.

Sections 3 and 4 give graph families on which the rank drops to zero. The second family can have all of the following at once.

* Every degree is three or four. Deleting any two vertices leaves a connected graph.
* There are no four-cycles and the treewidth is unbounded.
* The earlier, four-point correction needs rank linear in the number of vertices on a specified target layer, for **every** choice of prices and order.
* Allowing six-cycle improvements gives a linear sign formula for the minima on every target. The algorithm only needs one character test per target before witness recovery.

The last two items compare specific sign representations. The family is not proposed as a hard instance for arbitrary algorithms.

## 2. From a losing side to a pair exclusion

For a simple even cycle, partition its edges into alternating sides $A,B$. If their red counts agree and $A$ is strictly more expensive, record the clause that a minimum cannot contain all of $A$. The swap preserves every vertex incidence and the red count, and keeps every edge off the cycle that the matching used. This argument only needs equal total incidence of the two lists. The procedure may use an incomplete list of improvements.

Initialize the forbidden pairs with incidence conflicts, impossible colour budgets and the earlier two-edge improvements. In the hypothetical case that two currently compatible edges $i,j$ are selected, mark them present and apply these rules.

1. A present edge makes each of its forbidden partners absent.
2. If all but one member of a forbidden set are present, its remaining member is absent.
3. At a vertex that must be covered, if all but one incident edge are absent, the last one is present.
4. A vertex with no available edge, a fully present forbidden set or a simultaneous requirement of presence and absence gives a contradiction. Record $(i,j)$ as a new forbidden pair. It may now be used in every other case.

For any actual minimum using $i,j$, every implication is correct by induction on its time of insertion. A new pair is recorded only after a contradiction with these implications. Therefore no minimum is lost. The inference uses the presence of the specified pair only as a logical assumption, with no recursive matching search below it.

The implementation uses a bit for each initially compatible pair and two bit sets per edge, recording presence and absence. Prefix and suffix intersections implement all-but-one tests. Every nonterminal round either eliminates a bit or adds a new fact. There are at most $O(m^3)$ facts. Enumerating a cycle starts at one vertex, chooses an initial edge, then has no forward choice at any new degree-two vertex. A simple path has at most $n$ vertices. This gives the stated dependence on $w$.

In the sign calculation set the newly forbidden products to zero in **both** the crossing polynomial and the multiplied matching equations. No individual edge is deleted by this rule. The algorithm also retains the earlier sign plan if its rank was smaller. Red coefficient extraction and witness recovery are unchanged. In particular a recovered matching need not be cheapest.

[PairClosure.lean](../PairClosure.lean) proves the arbitrary-length exchange rule and soundness of finite Boolean derivations, including reuse of a learned exclusion with a different pair of assumptions. The theorem accepts additional clauses only under an explicit validity premise. It does not check the Python bit masks or the completeness of cycle enumeration.

## 3. Arbitrarily long paths

Take the rings of [six-vertex blocks](leading.md#5-an-unbounded-separation-from-correcting-all-signs). Replace every edge by a private path of any fixed odd length $L\ge3$. A used path takes both end segments. An unused one takes neither. Both patterns force the entire interior. Put the old red bit on the first segment only.

Order old vertices first, followed by each path's private vertices consecutively in path order from the smaller endpoint. For a block edge between row $a$ and column $b$ numbered from zero, give its first segment price $ab$. Other segments and links have price zero. A crossing in the old block has $a<a'$ and $b<b'$. Swapping columns saves $(a'-a)(b'-b)>0$ at unchanged red count.

The lifted four-cycle has length $4L$ but only four branching vertices. Assuming the two crossing paths are used forces all their segments and the unused patterns on the alternative two paths. This contains a whole losing side. Hence the corresponding pairs of end segments are forbidden, with width just four.

The remaining sign reduces to an affine function by the very same vertex equations used by the solver. Along a path, consecutive segment indicators sum to one. All end indicators of one path therefore agree. These substitutions inside any product follow by multiplying the internal vertex equations by the other variable. Segments between consecutive private vertices never cross. Two end segments of one used path contribute one bit. For two used paths on disjoint old endpoints the parity of their crossings equals the original interlacing bit by counting the four endpoint comparisons. Pairs sharing an old endpoint vanish by incidence after substitution. All nonzero old interlacings were just excluded. Thus the residual polar rank is zero, irrespective of the lengths.

Contracting the paths would also handle this example. The next construction has no degree-two vertices.

## 4. A family with no four-cycles and unbounded treewidth

### A fixed cell

Take eight rows and eight columns, indexed from 0. Row $i$ is adjacent to columns $i,i+1,i+3$ modulo eight. These are edges $3i,3i+1,3i+2$, respectively. Order all rows before all columns with local positions 0 through 15. Give an internal edge of length $d$ the price $d(16-d)$. The internal edges have one common colour, with the option to reverse the colour of edge 3 or edge 4, but not both. Internal degrees are three. Two rows have at most one common column because the six nonzero ordered differences of $0,1,3$ are distinct modulo eight.

In the uniform cell the following six full matchings, written as column strings in row order, rule out an affine sign on all states.

~~~text
01234567   01345672   01347562   01364572   04235617   04367512
~~~

Each physical edge occurs an even number of times. Five strings have odd crossing parity. An affine bit would sum to zero. [SixSwitch.noAffine](../SixSwitch.lean) proves this obstruction in Lean.

For the two-port version put one external incidence at the first and last positions. There are 33 full internal matchings and eight more with those ports omitted. The 18 strictly improving triples in [SixSwitch.trades](../SixSwitch.lean) leave five of each kind. On the survivors the sign bit is the parity of the number of selected edges in

~~~text
0, 3, 7, 8, 9, 13, 14, 16, 20, 21
~~~

Lean verifies that every listed exchange reduces price with exactly the same rows and columns, and checks the sign formula on every remaining state. No claim that just five full states are **globally** cheapest is needed.

### Four ports and arbitrary planar connections

A more useful cell has **four** ports, at local vertex positions $0,13,1,15$ in that order. Draw the internal vertices followed by four new tips around a circle. Join these ports in order to tips 16 through 19 by stubs with edge indices 24 through 27. Draw internal edges and stubs as chords. A local configuration covers each vertex 0 through 15 once. A tip may be uncovered. The crossing bit includes all crossings inside this disk.

Use the 18 exchanges above, omitting those that change the exceptional colour. The following lists give an affine correction for **every** configuration avoiding the remaining losing triples. In each row take the sum of the displayed edge indicators modulo two.

| Internal colour change | Improving triples used | Indices in the sign bit |
| --- | ---: | --- |
| None | 18 | 0, 1, 4, 5, 6, 10, 11, 12, 16, 19, 20, 21, 26, 27 |
| Edge 3 | 14 | 0, 3, 4, 5, 6, 10, 11, 12, 16, 18, 20, 21, 26, 27 |
| Edge 4 | 14 | 1, 5, 10, 11, 12, 15, 19, 20, 26, 27 |

This small calculation has two checks. [FourPorts.portsSign](../FourPorts.lean) enumerates the 16 possible subsets of attached tips and the completions of the remaining rows. Its proof uses the Lean kernel. Separately, the [local Python check](test_four_ports.py) derives the displayed masks by pair propagation and binary elimination without listing the completions. It ignores all four tip equations and the global colour count. It learns 61, 46 and 47 forbidden pairs, respectively.

Let the skeleton be a plane loopless graph of degree four, possibly with parallel edges. At each vertex put a copy of this cell in a disk. Attach its four incident edges in cyclic order to the four stub tips. Each connection between two disks is a single graph edge, not a path through extra vertices. These edges may have arbitrary colours and price zero. A matching uses a stub exactly when it uses that external edge. An internal losing triple could be replaced without affecting anything outside its cell. Hence every minimum satisfies the corresponding local sign formula. Intersections outside the disks are absent. Summing the formulas over the disks gives a linear correction for the drawing, adding both contributions for a link when needed.

### Why the vertex order does not matter

Compare the drawing above to the interlacing drawing in any chosen vertex order. First move the vertices by a plane homeomorphism so the two drawings have the same vertex positions. Use general position away from shared endpoints. For an edge $e$ its old and new arcs together form a closed curve. Denote its winding parity about another vertex $v$ by $p_e(v)$.

For vertex-disjoint edges $e=ab,f=uv$ the change in intersection parity is

$$
p_e(u)+p_e(v)+p_f(a)+p_f(b)\pmod 2.
$$

Indeed intersect the closed curve of $e$ with the old arc of $f$, then intersect the closed curve of $f$ with the new arc of $e$. An arc changes winding parity on crossing a closed curve. The mixed term occurs twice and cancels. Summing over matched pairs gives the linear correction with coefficient $\sum_{v\notin e}p_e(v)$ at $e$. This reduction also follows within the solver's identities. Multiply the coverage equation at $v$ by $x_e$ and discard products with incident partners.

Consequently the sign on minima has a linear formula at any target. More precisely, the local eliminations are available in the global calculation. Each local vertex is covered once, all local losing clauses are present at width six, and a pair using a stub corresponds to a pair using its external edge. Any additional bans can only add true zero relations. The local eliminations, followed by the drawing identity, put the quadratic part in the span of the global quadratic relations. Row reduction therefore gives rank zero. This last claim uses the small Python elimination check. The separate Lean sign certificate suffices for a direct linear test on the displayed decomposition without relying on that elimination check.

### An explicit sequence of skeletons

Take $b$ concentric cycles of even length $a\ge4$, with $b\ge2$. Join corresponding positions on successive cycles. On the innermost and outermost cycles duplicate the edges between positions $0,1$ and $2,3$ and so on, with a parallel edge in the free face. Every vertex now has degree four. Deleting at most two edges cannot disconnect it. In a nontrivial cut each partially cut ring contributes at least two edges. With only one partial ring, an adjacent intact ring adds at least one vertical crossing. With none, two consecutive rings on different sides give $a$ crossings.

Use one cell per skeleton vertex. All four chosen ports are independent, so a cycle traveling through at least two cells needs at least two internal edges per visit, even along parallel connections. The expanded graph is simple and has no four-cycle. It remains connected after any two vertex deletions. Within a cell this follows by checking the 120 pairs of vertices in [the 16-vertex graph](test_four_ports.py). Each deletion removes at most one external edge, so the skeleton stays connected. Contracting the cells gives a graph containing an $a$ by $b$ grid. Its treewidth grows without bound when both dimensions grow. For example the unions of one row and one column pairwise intersect. Their bag subtrees in any tree decomposition have a common bag, which must hit every such union, requiring at least $\min(a,b)$ vertices.

For the lower bound use $t=ab$ cells with uniform internal colours, half red and half blue. Take no links. All $33^t$ products of full internal matchings have target $4t$. The six-state obstruction above forces rank at least two on the difference space of each cell, with zero mixed second differences between cells. The argument of [the trade bound](trade-barrier.md#5-the-rank-lower-bound) gives rank at least $2t$, or $2(t-j)$ with at most $j$ selected exceptional edges. There is no four-cycle to eliminate any of the products using the earlier two-edge test, whatever the secondary price. The new calculation uses width six and rank zero.

This separation only concerns the sign method. It does not claim that the expanded graphs have no other polynomial-time algorithm.

## 5. Reproduction and scope

With CPython 3.13.17, assertions enabled and the standard library, run from this directory.

~~~sh
python3 -B test_conflicts.py random 371964 160
python3 -B test_conflicts.py block 8 10
python3 -B test_conflicts.py path 4 3
python3 -B test_conflicts.py path 4 5
python3 -B test_conflicts.py path 4 9
python3 -B test_four_ports.py cells
python3 -B test_four_ports.py dipole
python3 -B test_four_ports.py cylinder 4 2
python3 -B test_four_ports.py cylinder 4 4
~~~

| Instance | Vertices | Prior rank | New rank | What was tested |
| --- | ---: | ---: | ---: | --- |
| Two-port ring, four cells | 64 | 26 | 0 | Witnesses at 14 and 16, rejection at 15 |
| Subdivided rings | 104, 184, 344 | 8 each | 0 each | Rank and propagation only |
| Plane cylinder, eight cells | 128 | 58 | 0 | Rank, connectivity and propagation |
| Plane cylinder, sixteen cells | 256 | 114 | 0 | Rank and propagation only |

The prior rank is the rank returned before propagation, not necessarily the best possible. On the two-cell plane skeleton with four parallel links and a different internal colour change on each cell, the 32-vertex graph had exactly 1,365 perfect matchings by enumeration. Counts 7, 8, 9 occurred with multiplicities 293, 797, 275. All 17 decisions agreed at rank cap zero, including witness recovery on the positive calls.

On 160 seeded inputs of order 6, 8 or 10, the independent enumeration found 564 minimum matchings over 799 target queries. No learned pair occurred in one of these minima. The corrected sign was checked at each minimum. At rank cap four the solver returned 440 witnesses and 359 negatives, all agreeing with enumeration. In 73 queries a positive rank dropped to zero. These are checks on a new sample generator, not a paired comparison with the earlier random run.

To use the procedure on an input, run the following Python code in this directory. Edge indices in a returned witness are zero-based.

~~~python
from leading import solve
from test_conflicts import necklace

edges, cost = necklace(4, 8, 1)
for r in (14, 15, 16):
    answer = solve(64, edges, r, price=cost, cycle_width=6, rank_cap=0)
    print(r, answer["answer"], answer["previous_rank"], answer["rank"])
~~~

The [Lean replay guide](../lean-audit.md) describes the formal boundary. The plane drawing argument, global family and runtime are paper proofs. The Boolean derivation theorem is a soundness result and does not turn the Python evaluator into verified code. The [cubic construction](trade-barrier.md) gives a case that no fixed cycle width can resolve by these identities alone.
