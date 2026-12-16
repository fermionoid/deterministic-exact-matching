# Recovering full labels after deleting vertices from a graph constant in a quotient

**Draft reduction for independent review.** This extends the state argument of [holes.md][holes] after reading [@syoummer's option and reopening arguments][alg]. It is logically separate from [the proposed structural theorem](odd-groups.md). The graph input below is constant only after passing to a quotient. The desired output retains the full label.

## 1. Interface and consequence

Fix a finite abelian group $\Gamma$ of odd order, a proper subgroup $H$, and $Q=\Gamma/H$. Suppose an exact deterministic algorithm is available for the set of perfect matching totals on arbitrary $H$-labelled graphs in polynomial time for this fixed $H$. Let $J$ be a loopless multigraph with a perfect matching, with all perfect matchings having equal image in $Q$. For a prescribed set $D$ of at most $t$ vertices, the following reduction aims to compute the **full** $\Gamma$-valued spectrum of $J-D$ in time $n^{O(t+1)}$ times a polynomial in the input size and the cost of calls on smaller groups. Parallel copies have distinct identifiers.

**The easy oracle.** For any auxiliary graph whose perfect matchings have constant image in $Q$, check matchability first. Choose a reference, subtract its endpoint potentials, and use [the matching lattice lift](odd-groups.md#2-why-a-single-component-must-carry-every-direction) to move the normalized full sums into $H$. Call the smaller-group algorithm and undo the shift. Only complete matching sums are guaranteed to agree. This never justifies deleting vertices from the relabelled instance. Apply the oracle anew to each graph whose quotient constancy has actually been established.

**Application.** Assume that for each nontrivial subgroup $K\le\Gamma$ with a missing element, some bounded subset of a supplied perfect matching forces the total into a coset of a proper subgroup of $K$. Use induction on group order, starting with ordinary matching in the trivial group. Test all such small pin sets and proper subgroups by ordinary matchability and quotient constancy. If no successful pins exist at a sufficient budget, all values occur. Otherwise let $S$ be the pinned endpoints and $J=G-S$. For every even $D\subseteq V(J)$ of size at most $|S|$, take the sumset of

1. the spectrum on $S\cup D$ forbidding edges inside $D$, by enumeration, and
2. the full spectrum of $J-D$ by this note.

The union over $D$ is exact by the two-way matching split in [PR 2, §3][alg]. Witnesses follow by edge deletion on the original labelled graph, with exact set queries. For unknown constants use increasing budgets **at the current group order**. At each smaller order use its completed exact algorithm. An unsuccessful search for pins returns only a superset until every survivor has a checked witness. A search that finds a valid constant-quotient face is already exact by reopening. For a fixed group there are finitely many subgroups and the induction depth is bounded. This yields a conditional fixed-group polynomial bound, with no assertion of a practical exponent.

## 2. Why more information must be stored

A square with two matching costs $0$ and $p$ is constant modulo $p$, yet those costs differ modulo $p^2$. Replacing a free local completion by one representative loses information even before any vertex is deleted. Conversely, retaining one prescribed local choice forever can create too many parameters on a long decomposition branch.

We use the degree-demand states of [holes.md, §§2–5][holes]. At a node, each ordinary vertex has demand zero or one. A marker can have any nonnegative integral demand. Required edges form a set $F$ and all edges to be used at demands above one must be prescribed exactly. Each edge may be used at most once. Keep tables of full-group totals, with

$$
D_0=\sum_v |d_v-1|,\quad U=\sum_{uv\in F:\ d_u=d_v=1} 1,\quad P=D_0+U\le t .
$$

Reject impossible incidences or odd total demand. At the root the given deleted vertices have demand zero, all others one and $F$ is empty. At $D_0=0$, force $F$ and solve the remaining ordinary matching problem by the easy oracle. Every feasible completion extends to a complete matching of the node by the same $F$, so its quotient total is fixed.

For a nonbicritical node take the barrier of [holes.md, §2][holes]. Its rows $X$ and odd factor-critical columns $C_i$ have the same cardinality at least two. Index them by a reference assignment. An entrance $e=xv$, $x\in X,v\in C_i$, is usable precisely within a strongly connected component of the assignment digraph, denoted by an SCC. Entrances between SCCs are called crossing. Markers are removable with any partner, so they cannot be barrier rows. This invariant is preserved in children as in the original draft. In detail, deleting a marker and another vertex inside its column leaves each column odd. The remaining parent matching necessarily assigns one row per column by usable entrances. Deleting that marker and the newly created one in the child is possible by factor-criticality. The other marker case follows the same way.

For a usable entrance $e=xv$, all matchings on $C_i-v$ have a common quotient value. Indeed fix an intact external completion using $e$. The **full** list on $C_i-v$ is available from the easy oracle. The quotient value of $e$ plus that internal list is a sum of row and column potentials within each SCC. Subtract the reference assignment and flip directed cycles to obtain the potentials. Pairings on any prescribed remaining row and column subsets within one SCC therefore have a fixed quotient total, when feasible.

## 3. One canonical child per column

This is the main modification. For a column $i$ let $L$ denote its SCC. For every usable entrance $e=xv$ to $i$, prepare the list

$$
B_i(e)=w(e)+
\{\text{total of a complete assignment on the other columns of }L
\text{ using precisely the rows of }L-\{x\},\text{ with full internal completions}\}.
$$

Compute it as a bipartite matching table with a parallel copy for every full internal cost on each usable entrance. The row and column potentials give quotient constancy on this restricted table. Thus the easy oracle applies. A usable entrance gives a nonempty list. It has at most $|\Gamma|$ entries.

Make the child on $C_i$ and a marker $z_i$. Retain all edges internal to $C_i$. Add a copy of $z_iv$ of label $\gamma$ for each usable parent edge $e=xv$ and each $\gamma\in B_i(e)$. Keep the link to $e$. Every perfect matching of this child expands into a full assignment of $L$, so quotient constancy holds. The construction depends on the node, never on a demand state. A new marker edge stores the cost of **all of the other columns of its SCC** plus the chosen physical entrance. Its purpose is to let the child choose that entrance freely in one precise case.

Two modes of use avoid double charging.

* **Required marker edges.** When the parent has already specified the physical usable entrances to $i$, require one designated copy for each, chosen by a fixed ordering of the list. Set the marker demand to their number. Subtract their known synthetic labels from the answer and add the actual parent entrance weights. Other columns will be charged separately. This works even for several prescribed entrances. Their artificial exterior completions are bookkeeping only.
* **Free marker.** In the equality case below the child marker has demand one with no required edge. Remove the whole SCC $L$ from the ordinary assignment step. Use the child's full output, which already includes all costs of that SCC except separately retained crossing entrances into $i$. Each synthetic edge then represents an actual compatible exterior completion. No adjustment by the originally contemplated entrance is made.

The first mode requires the designated edges in the *child problem*. The table is for edge sets satisfying the child's explicit requirements. It does not require a separate global realization of the exterior of a synthetic edge that gets subtracted. At most $|\Gamma|$ copies per parent physical entrance are created. On every level of a branch, a given endpoint pair at a new marker can also be represented by one edge per achievable label for the free mode and one identifiable designated representative per needed original entrance for the required mode. A direct polynomial bound avoiding multiplicative growth is given in §6.

## 4. Transfers and the equality case

Consider the choices in one feasible parent edge set. Let $D_i$ count deviation within $C_i$ and let $a_i,b_i$ count its usable and crossing entrances, with $k_i=a_i+b_i$. For a separately treated column keep all required internal edges, decrement demands for crossing endpoints, and prescribe all usable entrances using the first mode. Charge crossing edges separately with their actual weights. Check every demand and every original required edge. For its child the deviation satisfies

$$
D'_0\le D_i+|a_i-1|+b_i\le D_0 .
$$

For $k_i=0$, $D_i$ is odd by parity, so $D_0-D_i\ge1$. For $k_i>0$, at least $k_i-1$ other columns are empty, each costing at least one deviation. If $a_i=0$, the stronger $D_0-D_i\ge k_i+1$ follows because equality at $k_i-1$ would force one outgoing arc at every row and unit indegree at every other nonempty column. Following row $i$ must return to $i$ before repeating any other vertex. The return arc would be usable. The parity of $D_0-D_i$ rules out the intermediate value.

When a crossing endpoint drops from demand greater than one to one, the deviation inequality saves at least two relative to adding one per decrement. At most one old edge there can newly count in $U$. Original unit requirements that disappear pay for new ones one for one. The only possible uncompensated increase in $P$ is the new marker requirement at $a_i=1$. In this case all of the following hold.

* $D_0-D_i=k_i-1=b_i$ and every row has an outgoing arc.
* Every old unit requirement stays inside $C_i$. The usable entrance was not required, and no high demand is decreased by a crossing entrance.
* Outside $i$ the only deviation consists of one unit at each of the $b_i$ empty columns.

Following the outgoing arc at $i$ gives a cycle with its unique usable incoming arc. The other incoming arcs to $i$ are crossing arcs. Every path from an empty column must end at $i$, since otherwise it would first reach a different cycle vertex with two incoming arcs. It cannot reach the SCC $L$ before $i$, since the last incoming arc of such a path would then be usable. All remaining selected arcs are on cycles. Hence rows of $L$ and columns of $L$ pair completely together counting just the usable entrance to $i$. All other columns of $L$ have no deviation or requirements. No row of $L$ is subject to a required entrance, since any such edge either would count as a unit requirement or would meet a high demand. The latter is impossible in the clean columns, and the usable entrance to $i$ is new.

Now use the free marker mode of §3. The unchanged crossing entrances at $i$ have already occupied their decremented endpoints. An arbitrary child solution picks a usable entrance and an actual full cost of the rest of $L$ compatible with it. Thus it expands to a valid parent solution. Conversely the original parent solution occurs among these choices. This removes the excess with no loss of costs. For implementation one need not establish extendibility of the original guess to free the port. Permit the mode only when all outside choices leave the full set of rows and columns of $L$ available except for the retained crossings into $i$, no old constraints tie those rows to an entrance, the other columns of $L$ are clean, and the revised child state fits. These are direct local checks. Such a branch is sound by construction. The preceding counting proves completeness.

For $D_0>0$ enumerate the row-row edges, exceptional columns and their entrances as in [holes.md, §5][holes]. Empty columns each cost a deviation, and their number bounds the total excess over one entrance in nonempty columns. Required edges number at most $U+2D_0$. Thus only $O(P)$ individual edges are guessed. Removing an entire freely handled SCC leaves a balanced number of rows and columns. In a clean remaining column use the full list of its interior for a usable entrance. A crossing entrance at $v$ uses the two-deletion query in the child removing $z_i,v$, of potential two, permissible since positive feasible $D_0$ is even. Process the other SCCs in topological order. At a prefix only $O(P)$ future columns are occupied, by the imbalance of the prefix after the guessed rows and columns are removed. Enumerate the outgoing choices. For the remaining local rows and columns use the easy oracle on the bipartite graph of usable entrances with full completion lists. Its quotient weights are row and column potentials. Store sumsets by the occupied future columns. For each choice, identities of required edges and all exceptional endpoint clashes have already been checked.

## 5. Bicritical nodes and two-port tables

Force the required edges first. This leaves an ordinary matching problem on a bicritical node with $O(P)$ vertices deleted, counting the ends of forced edges among the unavailable vertices. For a brick with more than ten vertices, equal degree implies equal weight in the quotient for all edge sets. Indeed the matching polytope has only degree equations in its affine hull, and the integral degree kernel is contained in the saturated difference lattice. By $2\Lambda\subseteq L$ and odd order, all of it maps to zero in the quotient. Thus an arbitrary remaining induced matching problem on such a piece has constant quotient sum whenever feasible. Small pieces can be enumerated, with parallel copies represented by lists.

Use the bicritical two-vertex-cut decomposition in [holes.md, §6.2][holes]. At a cut $u,v$, both internal sides are even and each has matchings covering neither or both ports. This follows by bicriticality and extension of an incident edge on each side. Assign the actual parallel $uv$ edges to one side and add a distinguishable virtual edge to both sides. For each side the intact states $00,11$ have well-defined quotient costs, because a complementary matching can be fixed. Their differences are equal on the two sides by comparing the two full assemblies. Use this difference as the virtual label in the quotient. The augmented pieces are again bicritical and quotient-constant. Recursively peel a smallest side at a two-vertex cut. Its augmented piece has no further two-cut, since any cut other than the ports would leave a component away from the surviving ports, contradicting minimality. Keep the virtual-edge identities to form a tree of pieces. The orders minus two are additive.

At a piece rooted towards its parent, the requested port pattern specifies which of the two parent ports this side covers. The parent virtual edge itself is unavailable in this local computation. For each child edge, use a table of full-group costs indexed by the four possible port states. The parent enforces deletion of the ports themselves. A child whose interior contains deleted vertices is damaged. Enumerate its state, occupy the indicated ports and add its cost list. Only $O(P)$ children are damaged at any one node, since interiors are disjoint. Reject incompatible occupancies.

Each clean child has only states $00$ and $11$. They may each have **multiple** full costs. Replace its virtual edge $uv$ by private vertices $x,y$ and the following options.

* The parallel edges $xy$ have the costs of state $00$.
* The parallel edges $ux$ have the costs of state $11$, and $yv$ has cost zero.

Only an internal pair or both external edges can be chosen, including when a port is already occupied. This represents the table exactly for the set of sums. Each local matching has quotient weight equal to a fixed offset plus the skeleton weight with the prescribed occupancies. The skeleton's degree vector is fixed after each guess. Thus the resulting auxiliary graph has constant quotient weight by the brick argument, and the easy oracle returns the full table. On a small skeleton enumerate its selected edges and combine lists directly. This also handles the last piece and the root. Cuts are used only to decompose the original intact bicritical skeleton. The private paths used in an oracle call need not be bicritical.

## 6. Complexity and check points

The barrier decomposition is fixed before queries. Its child orders sum to the parent order and decrease individually, so it has linearly many nodes in the original order. There is **no product of list sizes along an unbounded chain**. An original edge can be replaced by a list only when an endpoint is a row. The replacement turns that endpoint into a marker, and markers never become rows. The two original endpoints can thus cause at most two list expansions along the edge's lineage. Internal edges go to only one child. A factor $|\Gamma|^2$ per original edge suffices even without deduplication.

There are $n^{O(t+1)}$ possible demand and requirement states for fixed group order. The enumeration and SCC transitions are polynomial per fixed $t$, with no increase in the degree bound per depth because the tables are memoized on the fixed tree. All subsidiary oracle instances have polynomial size for fixed $\Gamma$. A group step uses the exact algorithm only for smaller groups. For a given graph ordinary matching, the group operations and the lattice normalization have polynomial bit cost. Set tables suffice for the decision procedure and edge deletion yields witnesses on the original graph.

The most delicate points for another reader are the charge for a free marker, which must include precisely its own SCC, the case of a crossing into a previously introduced marker, and the two-state clean virtual edge. Replacing the lists by a representative modulo the quotient in any of those cases is unjustified. This is a mathematical draft. No implementation, experiments or formally checked proof are claimed.

[holes]: https://github.com/fermionoid/deterministic-exact-matching/blob/e0a1eef97b61ae8631543a5aa2d63502ed7f6248/research/holes.md
[alg]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/prime-algorithm.md
