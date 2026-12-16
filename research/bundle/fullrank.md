# Exact Matching with an invertible starting matrix and invisible target coefficient

**Research draft for independent review.** We give a reduction concerning [Chao Xu's question](https://chaoxu.prof/pages/open-problems.html). It separates [restoring nonsingularity](minrepair.md) from detecting the requested coefficient. Developed with Codex for @fermionoid. No priority claim is made.

[Binary graph construction and witness maps](fullrank.py) · [Checks](test_fullrank.py) · [Arithmetic in Lean](../FullRank.lean)

## 1. What the reduction preserves

The [neighboring variant](adjacent.md) makes precisely the two degrees next to the target visible. The [serial variant](serial.md) gives opposite answers with identical observations from all sufficiently small edits.

For ordered vertices use the skew matrix with upper entries $x_e y^{w_e}$ on physical edges, where $w_e$ is the red bit. At $x_e=1$ for every edge call this the **unit evaluation**. Editing a position means replacing its multiplier by any rational number. The lower triangular entry changes by skew symmetry. The target is a coefficient of the Pfaffian in $y$.

**Theorem.** From an instance $G,r$ on $2h$ vertices, $h\ge2$ and $0\le r\le h$, construct in polynomial time a simple connected red-blue graph $H$ and a target $T$ with the following properties.

* A matching of the requested count exists in $H$ exactly when one exists in $G$. The two witness transformations are polynomial time. Counts both below and above $T$ always occur.
* At the unit evaluation the **entire** Pfaffian is a single nonzero monomial of degree strictly below $T$. The matrix is nonsingular over the rationals at every nonzero rational $y$.
* On a yes instance, **every edge** of $H$ lies in a target perfect matching. Nevertheless changing fewer than $h$ edge multipliers leaves the target coefficient zero. Some $h$ changes suffice, each just an increment by one. Any support of $h$ successful changes identifies an original target matching.
* The construction preserves bipartiteness for balanced bipartite input. The size before optional amplification is $O(h^2+|E(G)|)$ vertices and edges. For simple input this is $\Theta(h^2)$, so the necessary number of simultaneous edits is of order the square root of the output order.
* A further substitution with any $k\ge4$ makes the graph $(k-1)$-vertex-connected, preserves the same minimum number of changes and multiplies vertex count by $2k-1$. For simple input, in a uniform target matching of a yes instance, every resulting edge has probability at least a constant times $1/(h^2 k^2)$ and at most $3/k$.

The last property gives, for instance, a reduction at connectivity of order $\sqrt N$ and target response order $\Theta(N^{1/4})$ by taking $k=h^2$ and writing $N$ for the final vertex count. The edge-usage promise is conditional on feasibility. Our reduction does not need to decide feasibility to construct the graph.

The assertions concern the specified order and centre. They do not rule out input-dependent initial weights, global changes, contractions or other algorithms. A reduction is not a running-time lower bound. Compare the [earlier lift](response-lift.md), whose starting polynomial can vanish identically in every degree.

## 2. Paths with two states

A private path of odd length between two old vertices either covers both endpoints or neither, by parity of its internal vertex set. In the first case its odd-numbered segments are taken, starting at one. In the second its even segments are taken. Require a nonnegative integer cost $c$ on the active state by using $2\max(1,c-1)+1$ segments, with the first $c$ odd ones red and all others blue. The inactive state has cost zero.

Put the old vertices first and append the internal vertices of each path consecutively from the smaller endpoint to the larger. Inactive interior pairs have no crossings. The end segments of an active path cross once, and their crossing parity with another active path is the interlacing bit of the corresponding old edges. This follows by counting the four comparisons of old endpoints. The same rule with one comparison per end segment applies to a direct edge. Thus replacing an old edge by this path multiplies its active term by a minus sign.

Swapping the first two private vertices in the order reverses that **relative** sign. Those vertices are paired together in the inactive state, so the permutation and the orientation reversal there cancel. In the active state they are not paired together, giving just the permutation sign. Hence two parallel private paths of the same cost, one with this swap, have cancelling active terms when untouched. A direct blue edge and an ordinary length-three blue route also cancel when used as alternatives. These comparisons retain all outside choices.

## 3. Two copies and a selector

Put $B=6h$ and $T=B^2$. Make two copies indexed A and B, each with three vertices per original vertex. Call them the real port, the dummy port and the guard. Connect the guard to the two ports by separate private paths. Exactly one port must be left for an external match. Real ports pair according to the old graph through the two cancelling routes of §2 for each physical old edge. Dummy ports pair through single length-three blue routes on a complete graph. In the bipartite version use all opposite-shore dummy pairs and one additional private route for each pair of a fixed diagonal.

The guard cost depends on the exposed port. Assign that cost to the route from the guard to the **other** port.

| Cost | Copy A | Copy B |
| --- | ---: | ---: |
| Per guard when the real port is exposed | $B$ | $0$ |
| Per guard when the dummy port is exposed | $0$ | $3B/2$ |
| Per active real pair of old colour $w$ | $2w$ | $3w$ |

Write $k,l$ for the numbers of real pairs in the two copies and $x,y'$ for their red counts in old units. The total cost of the copies is

$$
C(k,l,x,y')=B(2k+3(h-l))+2x+3y'.
$$

Each copy contains an ordinary matching on any remaining dummy vertices after selecting a partial real matching. In the bipartite case both remaining shores have equal size.

Introduce two more terminals with parallel private selector paths. Each option chooses one copy to be active. The other copy is idle and has state $(j,c)$, either $(0,0)$ or $(1,c)$ for a colour $c$ that occurs in the input. These alternatives depend only on inspecting edge colours. Give the option the following cost.

| Active copy | Selector cost |
| --- | --- |
| A | $T-C(h,j,r,c)$ |
| B | $T-C(j,h,c,r)$ |

Use one path for the A-active option with idle state $(0,0)$. Use two cancelling paths for each other option. Every selector cost is at least three, leaving room for the connection in §4.

**Decoding.** The lower digit $2x+3y'$ lies in $[0,5h]$. Once a selector is fixed, attaining $T$ forces both digits separately. When A is active, equality $2k-3l=2h-3j$ implies $(k-h,l-j)=(3a,2a)$ for an integer $a$. The constraints $k\le h,l\ge0,j\le1$ force $a=0$. When B is active, $(k-j,l-h)=(3a,2a)$ and the same conclusion follows. For the lower digit the two possible differences are $(x-r,y'-c)$ or $(x-c,y'-r)$, each of the form $(3a,-2a)$. The idle coordinate has range at most one, forcing $a=0$. The active copy is precisely a real perfect matching of the old target count. These digit arguments and the cost bound are [checked in Lean](../FullRank.lean).

## 4. Connecting the three even pieces

For each copy take the middle edge of one designated dummy path. On the single selector path from §3 take its second and fourth edges, using a different one for each copy. Each connection therefore has two disjoint blue edges $ab$ in one copy and $cd$ in the selector. Keep them. Add a direct edge $ac$ and two alternatives from $b$ to $d$, a direct edge and a length-three path. All new edges are blue. For bipartite inputs order $c,d$ so that opposite shores meet.

In any perfect matching, parity of the even copy forces the two cross connections to be active together or inactive together. The additional path's private pair does not affect this parity. When the two connections are used we may replace them by $ab,cd$ and restore the unused path's middle edge. This gives a perfect matching of the same cost on the separate pieces. The two operations for the two copies are disjoint. Conversely the original separated matchings remain available. Every copy is connected through its dummy ports and guards, so the result is connected. No edge of a real route was touched by these connections.

**Coverage at the target.** Fix any old solution, when one exists. Each copy can be made active. Whenever it is idle it may take no real pair, or any single prescribed real pair. This covers both alternatives of every real edge and both states of every guard. Every dummy pair can be taken with the rest filled arbitrarily in an idle copy with no real pair. Each selector option can be used because a permitted one-pair idle state has an edge of the required colour. Every route may also be unused.

For a particular cross connection make its copy active and take one idle real edge in the other copy. The designated dummy path is unused and the single selector path is unused. Hence both blue middle edges are available to exchange. This covers each cross alternative. All inactive path segments can also be used in unconnected choices. Thus every physical edge occurs at the target. The [cover generator](fullrank.py) implements these choices.

## 5. Nonsingularity versus the requested coefficient

At the unit evaluation all matchings using a connection from §4 cancel in pairs by toggling its second cross alternative. Use the first active connection to make the involution unambiguous. All remaining matchings using any real pair cancel by toggling the first such pair's private route. All remaining paired selector options cancel. Only the single selector path and two entirely dummy copies survive.

The signed sum of all perfect matchings of a complete even graph in the all-ones upper-triangle orientation is one, by first-vertex expansion. Each of its dummy routes has the same relative sign. In the bipartite variant the ordinary dummy determinant has magnitude $\det(I+J)=h+1$ for the all-ones matrix $J$. The guard paths have fixed states in these terms. Consequently the full Pfaffian at the unit evaluation is

$$
\pm d^2\,Y^{T-2hB-2r},\qquad d=1\ \text{or}\ h+1
$$

with $Y$ the red variable and $d=h+1$ in the bipartite variant. Indeed the two all-dummy copies contribute $3hB$ and the single selector path contributes $T-5hB-2r$. Taking a B-active selector with idle state zero while still using only dummies gives ordinary count $T-3r+3hB>T$. The target is strictly interior regardless of feasibility.

**Any fewer than $h$ edits fail.** Even after editing arbitrary multipliers, each target matching has an active copy with $h$ real pairs, including after undoing any connections. Some used real pair has both of its alternative paths untouched by edits. Toggle the first such pair. The endpoint choices, the edited factors and the target are unchanged, while the sign reverses. The rule is an involution. This works even for formal multipliers on the edited positions and therefore also proves vanishing of all response degrees below $h$.

**Exactly $h$ edits suffice when feasible.** For each edge in an old target matching, increase the multiplier on the first segment of its first real route in A from one to two. All connected choices and paired selector options still cancel. With the single selector path, the idle copy uses only dummies. Any different projected solution in A has an untouched real pair and cancels. The chosen matching survives, since each pair of alternatives now has difference of magnitude one. The remaining target coefficient has absolute value $d$. Conversely any $h$ successful edits must intersect each real pair of some active copy. Otherwise the preceding involution still pairs every term. The $h$ positions thus identify an old target matching.

## 6. Amplification without disturbing the unit evaluation

Replace every vertex of $H$ by a cluster of $k$ ports and $k-1$ guards. Connect guard $i$ by blue edges to **all ports except $i$**, indexing from one. Replace each old edge by the complete rectangle of the same colour on its clusters. As in [the earlier cluster construction](response-lift.md#4-exact-polynomial-substitution), order clusters by old vertex and put ports before guards. There is exactly one external edge at each cluster. All old matchings lift. Bipartiteness is preserved.

At unit weights the vector of signed complementary guard minors is

$$
(1,\ldots,1,2-k).
$$

Indeed the row equations say that each of the first $k-1$ coordinates equals the sum of all coordinates. The last signed cofactor is $(-1)^{k-1}\det(J-I)=2-k$, fixing the normalization. The vector sums to one. For arbitrary multipliers let $g_{v,i}$ be these signed cofactors at vertex $v$ and $s_v=\sum_i g_{v,i}$. The effective multiplier of edge $uv$ is

$$
s_u s_v +\sum_{i,j}g_{u,i}g_{v,j}(x_{uv,ij}-1).
$$

This follows by summing the port choices independently in each matching. The constant sign from internal shore ordering cancels over the even number of clusters. At unit weights every old edge multiplier is exactly one. Incrementing the entry $(1,1)$ in a rectangle increments the old multiplier by one when guards are unmodified.

Even arbitrary guard edits cannot avoid the lower bound. Call an old edge touched only if its **external rectangle** contains an edit. Untouched old edges have multiplier $s_u s_v$. In the two choices on an untouched real pair's routes exactly the same vertices are covered, hence the products of these endpoint factors agree, including when some factor vanishes. The cancellation proof of §5 goes through unchanged. A set of $h$ successful edits must again identify a solution on projection.

After fewer than $k-1$ vertex deletions every cluster still has a port and every surviving guard still reaches one. The old graph is connected and each old edge gives a complete rectangle, so the new graph is connected. Deleting the neighbors of one guard gives equality. Every permitted internal edge can be forced while using any compatible exposed port, because the remaining square of order $k-2$ misses at most one position per row and column. This has minimum degree at least half its order. Thus every amplified edge belongs to a target matching when one exists.

### Probabilities of individual edges

Here assume simple input. In a uniform random target matching of the unamplified graph, each edge has probability $\Omega(1/h^2)$. To see this let $K$ be the number of old solutions, $D$ the number of all-dummy completions of an idle copy. Forcing a particular dummy pair or requesting a particular single idle real edge leaves $\Theta(D/h)$ dummy completions. In the complete graph case this follows by removing two vertices. In the bipartite variant the permanent of $J+I$ lies between $h!$ and $e h!$, by expansion on the additional diagonal. The same bounds with $(h-1)!$ apply after removing a row and a column.

There are $O(h^2)$ possible idle real edges, at most two paths for any option and at most three choices at each splice. Thus the total number of target matchings is $O(K 2^h D h)$. Each coverage choice of §4 permits all $K$ active solutions, all their route choices, and at least a constant times $D/h$ idle completions. For a real edge one uses its copy in idle mode so no active solution is prescribed. For an internal segment that requires the route to be unused, one can use an all-dummy idle state instead. This gives the claimed lower bound.

Conditional on an old matching in the amplification, the cluster choices are independent. Each exposed port allows between $(k-1)!/3$ and $(k-1)!$ internal matchings, by comparison with the derangements of $k-1$ objects. Each old matching therefore has the same number of lifts. Each specified port has conditional probability between $1/(3k)$ and $3/k$. A specified external edge has probability equal to its old probability times the probabilities of its two ports. For an internal edge the same derangement argument on $k-2$ positions after fixing an exposed port gives probability between $1/(3k)$ and $3/k$ after summing over the $k-1$ compatible exposed ports. This proves the amplified bounds.

## 7. Interpretation

An algorithm deciding Exact Matching on the promised instances of §1 would decide unrestricted Exact Matching by one polynomial transformation. Even requiring the graph to be well connected, the target to be strictly interior, and each edge in a yes instance to have nonnegligible target frequency leaves this reduction available. The construction is deliberately recognizable. The point is that these promises alone do not eliminate the need to solve the original problem. No lower bound on arbitrary deterministic algorithms follows.

## 8. Reproduction

The following checks ran under CPython 3.13.17 and Lean 4.37.0 on a CPU. They are internal finite tests, with assertions enabled.

~~~sh
python3 -B test_fullrank.py orientations 0
python3 -B test_fullrank.py codes 28
for i in 0 1 2 3 4 5 6 7
do
    python3 -B test_fullrank.py graph "$i"
done
for k in 4 5 6 8
do
    python3 -B test_fullrank.py amplify "$k"
done
cd ..
python3 -B verify_all_lean.py FullRank
~~~

The graph test reconstructs paths from incidences without consulting the builder's path directory. After contracting them it sums both ordinary and signed polynomials by vertex recursion. It checks the original feasibility by enumeration. On each yes case it constructs a family of physical target matchings covering every edge and verifies the projection of each witness. It checks successive prefixes of one revealing edit set. The proof for arbitrary edits is separate.

| Input index | Output vertices | Output edges | Target | All-target edges covered | Unit Pfaffian | Edited target coefficient |
| ---: | ---: | ---: | ---: | ---: | --- | ---: |
| 0 | 2,356 | 2,391 | 144 | 2,391 | $-9Y^{96}$ | 3 |
| 1 | 2,300 | 2,335 | 144 | Infeasible | $-9Y^{94}$ | — |
| 2 | 2,292 | 2,323 | 144 | Infeasible | $-Y^{94}$ | — |
| 3 | 2,268 | 2,311 | 144 | 2,311 | $-Y^{92}$ | -1 |
| 4 | 2,288 | 2,319 | 144 | 2,319 | $-9Y^{94}$ | -3 |
| 5 | 5,188 | 5,251 | 324 | 5,251 | $-16Y^{214}$ | 4 |
| 6 | 5,272 | 5,365 | 324 | 5,365 | $-Y^{214}$ | 1 |
| 7 | 9,148 | 9,251 | 576 | 9,251 | $-25Y^{380}$ | 5 |

An earlier path checker reordered vertices but missed the change in orientation of individual edges. All eight signed comparisons initially failed. The corrected checker records descents in the original physical order. It agrees with direct Pfaffian evaluation at two targets on all 720 labellings of a six-vertex graph with three paths. There were also 2,592 code checks through $h=28$ and 24 unit or modified table comparisons on small amplifications.

[FullRank.lean](../FullRank.lean) verifies the charge decoding for both modes and the selector size bound. The graph construction, matching correspondences, cancellation involutions, connectivity and probability estimates are paper arguments.
