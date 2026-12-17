# Exact Matching with a balanced split that leaves just one matching

**Research draft for independent review.** Developed with Codex for @fermionoid on [Chao Xu's Exact Matching problem](https://chaoxu.prof/pages/open-problems.html). The result identifies the search that remains even after all cancellation can be removed. It does not decide the general problem in polynomial time.

[Graph and witness maps](halves.py) · [Tests](test_halves.py) · [Results](halves-checks.json) · [Lean](../Halves.lean) · [Signed split sizes](partitions.md)

## 1. The reduction

Split the vertices into two equal groups. Delete all edges crossing the split. Can the edges that remain have a **unique ordinary perfect matching**, and can that matching have exactly $r$ red edges?

Consider the following promise.

* On a yes input at least one equal split works, and the matching after that split can be recovered by repeatedly matching a degree-one vertex to its only neighbor and deleting both.
* On a no input the entire graph has no perfect matching with $r$ red edges.

**Theorem.** Deterministic polynomial-time decision under this promise is equivalent to deterministic polynomial-time Exact Matching. The reduction to the promise has linear size in vertices plus edges. It preserves the red target and bipartiteness. It handles arbitrary graphs. In the basic construction there is a split for which one side induces disjoint blue edges and the other disjoint paths on four vertices. All vertices are accounted for. No sign computation is required to check this certificate.

One direction is immediate by ignoring the split on a promised input. We prove the other direction below. The construction uses no matching and no target. A matching is used only to prove existence of the split and to convert supplied witnesses.

For the [signed formulation](partitions.md#1-the-problem-left-after-fixing-both-group-sizes), the multiplier is one on within-group pairs and zero on crossing pairs, so its rank is at most two. The **whole** retained Pfaffian is $\pm Y^r$, for any vertex order. The target survives over every field, including characteristic two. A solver that merely finds some split with nonzero target coefficient on all these yes instances would already suffice.

## 2. Forcing the sizes by elementary counting

Take $2h\ge2$ vertices and $m\ge h$ edges. Handle elementary failures and the empty case separately. Replacing an edge $uv$ by $u,a,b,v$ with two new private vertices, its original red bit on the first edge and blue elsewhere, preserves all matching choices. Either the two outer edges are chosen, representing use of $uv$, or only the middle edge is chosen. No other possibility covers the private vertices.

1. Triple every edge as three indexed copies. Replace exactly $3(m-h)$ of the $3m$ slots by the paths just described, using the first slots in list order. The number of vertex pairs is now $H=h+3(m-h)=3m-2h$. The number of edges is $3m+6(m-h)=3H$.
2. Replace **every** edge of this intermediate graph by such a three-edge path. The result has $8H$ vertices and $9H$ edges. It is simple, including when the input had parallel edges. The stages preserve the red count and give exactly $3^h$ physical preimages of each old perfect matching.
3. Given any old witness, choose its first copies and extend through step 1. The intermediate matching has $H$ edges. Put all $2H$ intermediate vertices and the $2H$ private vertices on those selected paths in the first group. In the other group put just the private pairs of the $2H$ unselected paths. This is exactly $4H$ vertices on either side.
4. In the first group the selected paths form $H$ disjoint copies of the four-vertex path. In the second group there are $2H$ isolated blue edges. No edge between different paths remains within a group, since all intermediate edges were subdivided. This proves uniqueness, the leaf rule and the required red count.

Conversely **any** target matching of the output, from any method or split, projects through both subdivisions and the copies. Therefore an infeasible input cannot accidentally pass. On feasible inputs an algorithm for finding the split, followed by leaf removal, would recover an old solution. For a decision algorithm the usual self-reduction makes one fresh promised instance per edge-deletion question on the original graph.

The triple-copy step is convenient for coverage as well. If a connected input has every edge in some target matching, a specified copied slot can be selected, and can also be avoided by changing copies. Each new path can be used in either state in some target matching, so every edge stays allowed. To impose these conditions on unrestricted inputs one can start with the [connected coverage construction](fullrank.md#1-what-the-reduction-preserves), with its own transformed target and size overhead.

## 3. High connectivity and few possible split sizes

We give a separate amplification. Start with any connected nontrivial simple output of §2. Fix an integer $t\ge4$. Replace every vertex by a cluster of $4t-1$ vertices. Use $t$ ports $A_i$ and $t$ ports $B_i$ for $0\le i < t$. Use guards $a_i$ for $1\le i < t$ and $b_i$ for $0\le i < t$.

* Guard $a_i$ sees just $A_i$ and all $B_j$ with $j\ne i$.
* Guard $b_i$ sees just $B_i$ and all $A_j$ with $j\ne i$.
* These edges are blue. Replace each old edge by the full rectangle between the two port sets, with its old colour.

Any perfect matching uses all guards internally, leaving exactly one external port per cluster. It projects to an old matching. A split from §2 lifts by putting the $A$ ports and $a$ guards on the old side and the $B$ ports and $b$ guards on the opposite side. The two local group sizes are $2t-1$ and $2t$. Since there were equally many old vertices on each side, balance is preserved.

In the retained graph every guard has exactly one neighbor, its same-index port. The guards use all ports except $A_0$. The remaining graph on those free ports is the earlier retained graph exactly. Thus uniqueness and the leaf rule still hold. The port rectangle connects opposite shores whenever the original edge did, so bipartiteness is preserved by reversing the shore of the guards.

**Connectivity.** Each guard has degree $t$. Deleting fewer than $t$ vertices leaves ports in every cluster, all joined through the external rectangles, and every remaining guard sees at least one of them. Isolating a guard gives the opposite inequality. Hence the vertex connectivity is exactly $t$.

**Allowed edges.** One may expose any port. One may also prescribe an internal edge incident to any other port. To check the latter claim delete that guard, its matched port and the exposed port. For a nonempty subset of guards of a single type, one guard had $t$ neighbors, and $l\ge2$ such guards had $t+l$ neighbors. Losing two ports preserves Hall's inequality. For a subset meeting both types at least twice each, its union originally contained all $2t$ ports. With one type a singleton and the other of size at least two, the union had at least $2t-1$ ports and the subset has size at most $t+1\le2t-3$. With two singletons it had at least $2t-2$ ports. This proves the claim. Consequently all edges are still target-allowed if all old edges were.

**Size bound for signed tests.** Fix cluster order, ports before guards inside each cluster, and use the signed convention in [the partition argument](partitions.md). On boards the same local argument works with a shore determinant, since each guard row has a consistent orientation. If a within-class signed coefficient is nonzero, even for an unbalanced split, the selected fraction of vertices differs from $1/2$ by at most

$$
\frac{5}{2(4t-1)}.
$$

To prove this, colour membership in the split by a bit. In any viable cluster one colour has equally many guards and ports, and the other has one more port than guards. The second colour is forced on the exterior edge. Group by the projected matching, leaving the choice of exposed port free. In the first colour the local sum is a determinant on its guards and ports. In the second colour it is the corresponding determinant with an extra row of ones, by expansion in that row. The common sign follows by moving the exposed port first and the remaining even-sized groups past it, as in [the split calculation](partitions.md#5-moving-the-entire-spectrum-towards-the-middle). The external colour and red count do not depend on the exposed index. Thus a singular local factor makes the entire signed coefficient zero.

The guard matrix together with an all-ones row has rank at most $t+1$. Indeed each $a_i$ row plus its $b_i$ row is the all-ones row. Neither colour can therefore have more than $t+1$ ports, hence neither has fewer than $t-1$. Its number of vertices is twice the number of its ports or one less. The range $[2t-3,2t+2]$ proves the bound by summing over all clusters. Arbitrarily reorienting edges of a nonbipartite graph need not preserve this signed bound. The positive certificate by uniqueness works under every order.

The amplification multiplies vertex count by $4t-1$ and uses $O(t^2)$ edges per old vertex or edge. Taking $t$ polynomial in the old size is allowed. High connectivity and near balance do not furnish an algorithm to locate a successful split.

## 4. Internal checks

[Halves.lean](../Halves.lean) models the second subdivision with three Boolean choices per indexed slot. At the two private vertices it checks that exactly one incident segment is used. On the old vertices it checks the endpoint list up to permutation. It proves projection, extension, preservation of the red target, balance at the specified density and uniqueness even among matchings with no red constraint. It also checks the arithmetic of the first step. It does not formalize the entire preprocessing, the connectivity amplification or the Python programs. See the [replay record](../lean-audit.md).

The [record](halves-checks.json) corresponds to these commands, using CPython 3.13.17 from this directory with assertions enabled.

~~~sh
for start in 0 243 486
do
    python3 -B test_halves.py four "$start" 243
done
for t in 4 5 8 12
do
    python3 -B test_halves.py local "$t"
done
python3 -B test_halves.py cases 9713 72
for t in 0 4 8 16
do
    python3 -B test_halves.py wide "$t"
done
~~~

* Among all 729 labelled graphs on four vertices with positions absent, red or blue, 13 had fewer than two edges. On the other 716 graphs an independent memoized matching recursion checked all 2,148 counts and the exact multiplicity of the subdivision. There were 820 feasible targets. For each of 972 old perfect matchings the retained graph had exactly one matching and leaf removal projected back to the given matching.
* At $t=4$ all 6,435 choices of the two local colour sets with the required size difference and fixed exterior colour were checked. All 1,296 pairs with both determinants nonzero had three to five selected ports. Across four parameters 8,749 prescribed internal edge and distinct exposed port combinations were checked by augmenting paths.
* On 72 more input graphs, including parallel edges, the lifted split was decoded on the physical graph and projected back exactly. Nine checks also shuffled vertex names, edge order and endpoints for leaf removal.

For the complete three-by-three board with precisely its first row red, every matching has one red edge. No rank-two table works on that board. The following are the sizes after the reduction, always with the same target one. We supplied a matching to construct each split.

| Amplification | Vertices | Edges | Vertices per side | Edges after the split | Minimum degree before |
| --- | ---: | ---: | ---: | ---: | ---: |
| None | 168 | 189 | 84 | 105 | 2 |
| 4 | 2,520 | 16,800 | 1,260 | 7,224 | 4 |
| 8 | 5,208 | 68,544 | 2,604 | 26,712 | 8 |
| 16 | 10,584 | 276,864 | 5,292 | 101,976 | 16 |

The last graph is large because of the chosen transformation. These are verification examples and do not measure performance on unknown large instances.
