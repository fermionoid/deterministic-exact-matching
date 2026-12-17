# How many matching edges does it take to stop every improvement?

**Research draft for independent review.** Developed with Codex for @fermionoid while working on [Chao Xu's Exact Matching question](https://chaoxu.prof/pages/open-problems.html). The square-root bound below is for a covering linear program. It is neither a lower bound for Exact Matching nor a deterministic polynomial algorithm for the original problem. No priority claim is made.

[Joint paper](output/pdf/negative-cycles.pdf) · [Deleting alternatives](arc-cover.md) · [Prior work](cycle-prior-art.md) · [Directed algorithm](median_cover.py) · [Fractional cover and examples](negative_cover.py) · [Graph checks](verify_negative_cover.py) · [Median checks](verify_median_cover.py) · [Results](negative-cover-checks.json)

## 1. Three ways of measuring the obstruction

Fix a perfect matching $M$ with $n$ edges and costs in $\{0,1\}$. A negative alternating cycle is one whose flip from $M$ strictly decreases cost. A pin forces one particular edge of $M$. This differs from the [order-dependent decoder lower bound](order-boundary.md), where a prefix and an optimization sign can be chosen as well. Pinning a set makes $M$ cheapest among the remaining choices exactly when the pins meet every negative alternating cycle. In one direction a surviving cycle is an improvement. In the other direction any cheaper matching would differ on disjoint alternating cycles, one of which must improve.

On a bipartite graph, number the rows and their matched columns together. The edge from row $i$ to column $j$ gives an arc from $i$ to $j$ of cost equal to the new cost minus the reference cost in row $i$. Alternating cycles are simple directed cycles with this same total gain. Pins delete vertices. Parallel alternatives give loops. The directed upper bound below allows **all** arc costs in $\{-1,0,1\}$, with no consistency assumption on the signs leaving one vertex.

Write $\nu$ for the maximum number of disjoint negative cycles, $\tau$ for the minimum number of pins, and $\kappa$ for the fractional optimum

$$
\min \sum_i x_i\quad\text{subject to}\quad
x_i\ge0,\qquad \sum_{i\in C}x_i\ge1
\quad\text{for every negative cycle } C.
$$

In a general graph the index $i$ is an edge of $M$ and a cycle uses its reference edges. Always $\nu\le\kappa\le\tau$. When there are no negative cycles all three are zero.

**Results.**

* Already on simple bipartite graphs, $\nu=1$ and $\kappa<2$ are compatible with $\tau=\Omega(\sqrt n)$. Every negative cycle in the example uses a constant fraction of all the matched edges.
* For directed graphs with unit-range costs, a deterministic polynomial algorithm gives a cover of size $O(\sqrt{n\kappa}\log(2+\kappa))$. Thus the worst-case integrality gap on at most $n$ vertices is $\Theta(\sqrt n)$, also on bipartite matching inputs. Indeed $\log(2+x)/\sqrt x$ is bounded for $x\ge1$. This describes a particular relaxation. It gives no hardness of approximation for other algorithms.
* For general red-blue matching inputs the [separator argument](general-search.md) gives the related bound $O(\sqrt{n\kappa}\log^{3/2}(2n))$. Section 7 explains the odd parts that arise outside the bipartite case. The [constructive version](general-cover.md) uses light improving cycles without assuming a polynomial separation oracle for that fractional program.

The lower-bound device is closely related to the long and short route construction in [Baier et al., Length-Bounded Cuts and Flows, Theorem 1 and Figure 1](https://page.math.tu-berlin.de/~skutella/ICALP06-final.pdf#page=5). Here it is a directed ring with gains realized by red and blue matching edges. The constraints are on signed cycles. For a related **arc** deletion problem with rational costs see [PACS 2024, Question 2](https://pacs2024.github.io/pacs2024-open-problems.pdf#page=1). The present upper bound concerns **vertices** and uses both integrality and bounded magnitude of the arc costs.

## 2. A ring of choices

Fix an odd $k\ge3$ and write $s=(k+1)/2$. Use $k$ stages in a directed ring. In each stage there is one long route, a directed path on $k$ vertices, and $s$ short routes, each a single vertex. Connect each route end to every route start of the next stage, including the wrap to the beginning. Internal arcs have cost zero. A transition out of a long route costs $-1$ and a transition out of a short one costs $+1$. There are $n=k(k+s)$ vertices.

This is exactly a matching example. Take one diagonal reference pair per vertex, red just at the last vertex of each long route. Transitions from those vertices are blue, transitions from the short vertices red, and internal path arcs blue. The graph is simple. Every nondiagonal edge is on a one-lap cycle, so every edge is allowed in some perfect matching.

A simple cycle must complete whole laps. Each long route can occur at most once. A negative cycle needs more than half of all its visits to be long, so it makes exactly one lap and uses at least $s$ long routes. Conversely any such choice works. In particular

$$
\text{shortest negative length}=k+(k-1)s,\qquad
\nu=1,\qquad \tau=s,\qquad \kappa=k/s .
$$

Any two negative cycles use a common long route. Pin one vertex on each of $s$ different long routes and no improvement survives. With fewer pins, some short option remains in every stage and at least $s$ long routes remain intact. Use all intact long routes. More precisely the least possible remaining cost improvement after $j$ optimally placed pins is $\max(0,k-2j)$, since two negative cycles cannot be disjoint.

For the fractional upper bound place $1/s$ on a single vertex of each long route. For the matching lower bound choose $s$ long stages uniformly and use uniform short routes elsewhere. A long vertex is visited with probability $s/k$ and a short vertex with probability $(k-s)/(ks)\le s/k$. Taking the expectation of the fractional constraint proves $\kappa\ge k/s$. The ratio is $s^2/k$. For example at $k=11$ there are 187 matched pairs. No negative cycle has fewer than 71 pairs. Every two such cycles intersect, but six pins are necessary and sufficient while the fractional optimum is $11/6$.

## 3. Turn fractional length into number of vertices

Take any feasible fractional cover of positive total mass $X$, with at least one negative cycle. For each vertex use

$$
l_i=\max(1,\lceil n x_i/X\rceil),\qquad
q=\lceil n/X\rceil.
$$

Replace the vertex by a directed chain on $l_i$ vertices, putting all incoming arcs at the first and all outgoing arcs at the last. Give internal arcs zero cost. The new order $N$ is at most $2n$, and every negative cycle has at least $q$ vertices. A transversal pulls back by replacing a chosen chain vertex with its original owner. Deleting repeated owners can only reduce its size.

For the matching version replace each reference edge $uv$ by an odd path of length $2l_i-1$ with private internal vertices. In the reference state the path uses $l_i$ alternating edges and covers both old endpoints. Put the old bit on its first edge only. In the other state the $l_i-1$ internal matching edges are blue. There is a bijection of perfect matchings preserving costs. A negative alternating cycle expands by using all reference pairs on the changed paths and conversely. Thus the same length and projection statements hold in pair units on arbitrary graphs.

## 4. Directed rounding using medians on a cycle

**Lemma.** In a digraph on $N$ vertices with arc costs in $\{-1,0,1\}$, if every negative cycle has at least $q$ vertices, $1\le q\le N$, a deterministic polynomial algorithm deletes

$$
O\left(\frac{N}{\sqrt q}\log(2N/q)\right)
$$

vertices meeting all negative cycles. Keeping the logarithm on the *ratio* is important when $q$ is comparable to $N$.

Let $b=\lfloor q/8\rfloor$, $c=\max(1,\lfloor\sqrt{b/2}\rfloor)$, $L=\lceil\log_2(2N/b)\rceil$, $R=cL$, and $D=2R$. If $b=0$, handle this before defining $L$. If $b=0$ or $D+4b>q$, take all vertices. This obeys the asymptotic bound since in the latter case $D>q/2$ implies $L=\Omega(\sqrt q)$.

Work separately on strongly connected components. Ignore a component of size below $q$. For a current component of size $m$, minimize an assignment with the directed arcs as positions and a zero-cost loop at every vertex. Its negative optimum value in absolute terms, denoted $g$, is the maximum total improvement by vertex-disjoint cycles. An integral assignment dual $u_i,v_j$ satisfies $u_i+v_j\le w_{ij}$, including $u_i+v_i\le0$. Delete all vertices with strict diagonal inequality. At most $g$ are needed because their integer slacks sum to $g$. All remaining cycles are nonnegative by summing the dual inequalities.

Use this deletion only if $g\le mD/b$. Otherwise the optimal assignment contains a cycle of length $l$ and cost $-G$ with $G>lD/b$. We will cut off a set having at least $b/2$ vertices with a small boundary.

**A median drop.** In the cyclic list of $l\ge q$ vertices form $\lfloor l/b\rfloor$ consecutive blocks, the first ones of size $b$ and the last of size between $b$ and $2b-1$. At each vertex write the sum of costs of preceding arcs from the start, excluding the arc leaving that vertex. Let $m_i$ be an ordinary median of the numbers in block $i$. For the block after the last use the first median **minus $G$**, continuing the same cumulative sum into the next lap. The successive drops telescope to $G$, so some drop exceeds $D$.

Let $U$ be the vertices at or above the earlier median in this pair of blocks and $V$ the vertices at or below the later one. Both sets have size at least $b/2$. **Every** forward interval from a vertex of $U$ to a vertex of $V$ has fewer than $4b$ arcs and cost strictly below $-D$. If there were a return path of at most $D$ arcs from any vertex of $V$ to any vertex of $U$, the resulting closed walk would cost less than zero and have length below $q$. Decomposition into simple cycles contradicts the assumption. This also works at the cyclic boundary with the continuation just specified.

**Small boundary.** The forward ball of radius $R$ from $V$ and the backward ball of radius $R$ from $U$ are disjoint. One of them has at most $m/2$ vertices. Start that search again at radius zero. If each of its next $R$ layers had size at least the current size divided by $c$, growth would be by a factor of at least $2^L$ in $R$ steps. The initial size is at least $b/2$, so the ball would have size at least $N$. Take the first smaller layer. Delete that layer, charging less than $1/c$ per vertex of the preceding ball. In the remaining graph no strongly connected component meeting that ball can extend beyond it. Recompute components and recurse.

**Total.** Each time a vertex is charged, its component size at least halves while the preceding ball still has at least $b/2$ vertices. Thus it is charged at most $L$ times. The terminal dual deletions charge disjoint component sizes. The overall count is at most

$$
NL/c+ND/b.
$$

Every step uses ordinary assignment and graph search. There are polynomially many steps since each cut deletes at least one vertex. Without the median sets, growth starting at one vertex would introduce a logarithm of $N$ even in the large-girth case.

## 5. Getting the cover without an LP solver

For the integrality-gap statement take $X=\kappa$ in §3. Then $N\le2n$, $q\ge n/X$, so §4 gives $O(\sqrt{nX}\log(2+X))$. The same order holds for an algorithm returning $X=O(\kappa)$. Here is a direct way to get one.

Given nonnegative integer masses $z_i$, find a negative directed cycle of minimum mass by dynamic programming over a start vertex, an endpoint, at most $n$ steps and the integer arc sum between $-n$ and $n$. Charge a mass on leaving each vertex. Retain a minimum mass for each state, breaking final ties between negative closed walks by length. A minimum of shortest such length is simple, since otherwise a negative component of the walk has no greater mass and shorter length. This also detects the absence of any negative cycle.

Start with all masses one. On each of $T=2n(1+\lfloor\log_2 n\rfloor)$ rounds take a minimum-mass negative cycle of mass $m_t$ and double the masses on its vertices. Before doubling, $z/m_t$ is a feasible cover. Keep the lightest candidate. Write $Z_t$ for total mass before the step.

For an optimal fractional cover, the sum of its masses over all the chosen cycles, with multiplicity, is at least $T$. Some vertex was therefore visited at least $T/\kappa$ times. The final total mass is at least $2^{T/\kappa}$. On the other hand it is at most $n\exp(\sum_t m_t/Z_t)$. As $\kappa\le n$, some round has $m_t/Z_t\ge(\ln2)/(2\kappa)$. This bounds the best candidate by $2\kappa/\ln2$. The bit lengths are polynomial. Truncating coordinates at one preserves feasibility. The [implementation](median_cover.py) uses the round count $2n\cdot\mathrm{bitlength}(n)$ and also compares the final cover with the result of the direct dual test on the original graph.

### A sharper dependence on the fractional value

The [joint paper, Sections 3 and 8.3](output/pdf/negative-cycles.pdf), gives the stronger upper bound $O(\sqrt{n\kappa L_\kappa J_\kappa})$ in the directed case, with $L_\kappa=\log_2(2+\kappa)$ and $J_\kappa=\log_2(2+L_\kappa)$. In a component of size $m$ grow the smaller median ball. At current size $s$ the minimum required growth is scaled by $\lfloor\log_2(m/s)\rfloor$. The charge per vertex telescopes while the radius is bounded by the sum of reciprocal scale indices. The original version above is still available. Use the keyword argument `adaptive=True` in [median_cover.py](median_cover.py) for the new rule.

A high-girth substitution forces $\Omega(\sqrt{n\kappa L_\kappa})$ even on red-blue boards. It shows why the growing-parameter version cannot simply drop every logarithm. The stretching step has a direct precedent in [Even, Naor, Schieber and Sudan, Section 3](https://people.csail.mit.edu/madhu/papers/1995/fes-conf.pdf#page=6). For integer arc weights bounded above by one, cap any very negative cost at $-n$ in the minimum-mass dynamic program. This preserves negativity of simple cycles. The code now accepts this larger cost domain.

## 6. What the ring rules out

For odd $k$ the shortest negative cycle has length $\Theta(k^2)$ in a graph on $\Theta(k^2)$ pairs. Its pin requirement and ordinary improvement are both $\Theta(k)$. Take any number of disjoint copies. With $q$ the common negative girth this yields a family needing $\Omega(n/\sqrt q)$ pins under that local condition, regardless of how cleverly they are placed. The same order holds for the total cost gap. In particular a bound $O(n/q)$ from local non-improvement alone would fail already on boards.

There is also no bound by a function of the **number** of disjoint improving cycles alone. For one ring that number is one. These are limitations on making a *given matching* optimal. The ring itself has a short combinatorial description and an Exact Matching solver is free to use other witnesses or completely different methods.

## 7. What transfers to arbitrary graphs

Here $N$ counts matching edges after the stretch in §3. We prove the following consequence of the existing [general separator and optimization proof](general-search.md). Suppose every negative alternating cycle relative to the reference matching uses at least $q$ reference edges, $1\le q\le N$. Then

$$
\tau=O\left(\frac{N\log^{3/2}(2N)}{\sqrt q}\right).
$$

The directed closed-walk argument of §4 cannot simply be applied to the two orientations of a matched pair. We use it only within genuine assignment problems. This section gives the existence argument. A [separate algorithm](general-cover.md#2-the-alternative-on-an-unweighted-set-of-reference-positions) finds either the cover or a short improving cycle.

Take $L=\lceil\log_2(4N)\rceil$ and $a=\lfloor\sqrt{q/(L+1)}\rfloor$. Assume $q$ exceeds a sufficiently large absolute constant times $(L+1)^3$, since otherwise pinning all pairs obeys the bound. In particular $a\ge4(L+1)$ and $R=512a(L+1)^2$ is less than $q/4$.

Use [the separation step](general-search.md#3-what-a-long-augmentation-buys) with the specified matching. Discard disallowed edges after each split. Retire components of size at most $a$ and the assignment regions of [§2 there](general-search.md#2-components-that-can-be-solved-separately). Whenever a two-exposed-vertex matching on a remaining component has no augmentation within $R$ added edges, use the separation step again. Its total charge is at most $288(2N)L/a$ pins. That accounting needs $a\ge4(L+1)$ and makes no use of the original fourth-root choice of $a$. Pinning reference edges or restricting to a component never creates a new negative cycle. Small components already have no negative cycle.

**Components with short repairs.** Compare with an ordinary minimum on each such component. Use [the sliding-window repair](general-search.md#5-comparing-the-suffix-with-an-ordinary-optimum) with short threshold $q-1$. In a cycle of length at least $q$, change a window of $q-1-R$ consecutive new edges, removing one additional matched edge, and repair the two vacancies. The repaired matching changes at most $q-1$ pairs, so it cannot improve. Each window therefore has gain at least $-R$. Summing over the circular starts bounds the total gap on these components by $NR/(q-1-R)$. The [two-pins argument](general-search.md#5-comparing-the-suffix-with-an-ordinary-optimum) makes the reference cheapest with at most twice that many pins.

**Assignment regions.** This step is needed because a region containing many small odd sets need not itself be small. Each odd slot $C$ sends exactly one edge to the distinguished set $Z$. Put $s_C=(|C|+1)/2\le a$. This counts the reference edges internal to the slot together with its assigned external edge. The sum of these sizes over all regions is at most $N$. The reference cost in a slot is already minimum with its own external edge fixed. Otherwise changing only this slot would be an improvement on at most $a$ pairs.

Contract each reference assignment to a vertex indexed by its slot. An arc from slot $I$ to slot $C$ chooses the distinguished vertex normally assigned to $I$, a physical entrance into $C$, and a minimum internal completion there. Its cost is the chosen total in $C$ minus the reference total in $C$, in the interval $[-s_C,s_C]$. A directed cycle of total slot size below $q$ has nonnegative cost. Otherwise the corresponding matching would improve while changing fewer than $q$ pairs. The zero-cost reference loops are retained.

For distance purposes expand the contracted vertex of $C$ to a directed chain on $s_C$ vertices, with incoming arcs at its first and outgoing arcs at its last. Give arcs unit *length* for these distance computations, keeping the original signed costs for comparisons. The distance bound is used between **first** vertices. A walk between them consists of complete source slots, so its length is their total size. Its cost can instead be accounted to the destination slots, whose total size differs by at most $a$ from that length.

By the [directed layer argument](short-cycles.md#4-small-diameter-throughout-a-deletion-sequence), or the following direct version, $O(NL/a)$ vertex deletions suffice for directed diameter $D=O(aL)$ in each remaining strong component. If two vertices are farther apart than $2aL$, one of the forward and backward balls at radius $aL$ has at most half the component. Some next layer costs at most $1/a$ times the current ball by doubling every $a$ growth steps. Delete it and charge the ball, which now lies in components of at most half the previous size. Repeat. For each deleted vertex pin its slot's reference entrance. An intact chain on a remaining directed cycle can use the diameter bound. Indeed a partially deleted chain is on no directed cycle. Nor can it occur internally on a return path between vertices of the same strong component, since that path can be closed. Thus discarding all broken chains does not lose the bound for cycles that remain.

Compare an ordinary minimum assignment with the reference on the unpinned slots. Each improving cycle has total size $B\ge q$. Greedily partition that cycle into consecutive segments of total source size at most $\lfloor q/2\rfloor$, taking each as long as possible. The number is $O(B/q)$ because each slot has size at most $a < q/4$. Close each segment by a return of length at most $D$, where $D < q/4$ by the parameter choice. Total closed length is below $q$. Its signed cost is nonnegative by decomposition into simple slot cycles, and the cost of the return is at most $D+a$. Thus the improvement is $O(B(D+a)/q)$. Summing over disjoint cycles bounds the remaining gap by $O(N(D+a)/q)$.

Use the integral assignment dual on the **contracted** slots. Pin the physical reference entrance of each slot with a slack reference diagonal. An entrance so fixed cannot be used by any other slot and its internal cost cannot improve. All other assignment cycles have nonnegative cost by the dual. This handles the retired regions without pinning all vertices of any large region.

Combining the estimates yields

$$
O\left(NL/a + NR/q + N(D+a)/q\right)
=O\left(N(L+1)^{3/2}/\sqrt q\right).
$$

The stretch in §3 gives the stated bound on arbitrary matching inputs. The proof uses the earlier separator lemma and two-pins result as inputs. Neither the general-graph extension here nor the median proof has been formalized in Lean.

## 8. Internal reproduction

[The complete input/output record](negative-cover-checks.json) lists the arguments for each driver. With CPython 3.13.17 and assertions enabled, run the following in the research directory.

~~~sh
python3 -B verify_negative_cover.py ring 3
python3 -B verify_negative_cover.py ring 5
python3 -B verify_negative_cover.py ring 11
for start in 0 1024 2048 3072
do
    python3 -B verify_median_cover.py all "$start" 1024
done
python3 -B verify_median_cover.py random 87211 420
python3 -B verify_median_cover.py words 10 3
python3 -B verify_median_cover.py varied 3639 3600
python3 -B verify_median_cover.py long 1024 3
python3 -B verify_median_cover.py long 2048 0
~~~

* At $k=3,5$ direct enumeration checked the negative cycles, pairwise intersection, exact transversal size and girth. The same calculation was compared to 162 constrained assignment optima. For $k=3,5,7,9,11$ a separate walk dynamic program checked both girth and minimum mass. The assignment algorithm checked the stated cost improvement for the specified pins.
* On all 4,096 loopless directed graphs on three labelled vertices with arcs absent or of cost $-1,0,1$, and 420 additional graphs with up to seven vertices, every returned set met every enumerated negative cycle. In 3,670 of these 4,516 cases the set had minimum size by exhaustive search. The small orders primarily test the fractional cover, dual and fallback logic.
* The median test used all words over $-1,0,1$ of lengths 8, 9 and 10 at widths 1, 2 and 3 respectively, and 3,600 further seeded words. It checked 743,140 endpoint pairs in 102,755 reported drops, including 21,601 drops at the wrap between laps. The wrap-only test at 1,024 vertices reported a drop of 65 against a threshold of 64.
* The dedicated long-cycle cases exercise the actual cuts. A negative 2,048-cycle needed one deletion. With two vertices per layer and all transitions present between 1,024 consecutive layers, the returned cut removed both vertices of one layer. A separate 1,024-cycle of total cost $-1$ used a single dual pin and no separator.

The directed code computes a valid cover and a size guarantee. It is not intended as an exact optimizer. In particular, the elementary doubling routine is expensive on large graphs. The long-cycle tests use the certified girth interface directly.
