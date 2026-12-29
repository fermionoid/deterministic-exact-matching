# 8. Reopening vertices with a finite group of matching differences

**Research proposal by @syoummer, with Codex assistance.** This is a proof-aware extension of [@fermionoid's constant-weight deletion argument][holes] and the [odd-order quotient draft][odd] at [437bec55](https://github.com/fermionoid/deterministic-exact-matching/tree/437bec55d3589f12e4ea5d81da67498deda4eb65). The split at the reopened vertices also appears in [PR #2, §3][early]. I use the barrier decomposition, assignment components, free choice at one marker and small-brick exception from those notes. The quotient draft already keeps full costs for a free marker's component and for both intact states at a two-vertex cut.

Here the oracle takes labels in the original group under a promise on **differences**. The proposal uses required edges assigned injectively to deleted vertices, cancellation of virtual edges with a separate budget, and truncated sets of actual totals. It allows an infinite ambient group and even torsion. It assumes no theorem about finding a small set to pin. [The algorithmic reduction](general.md) explains when the oracle can itself be supplied by induction.

## 8.1. Statement and accounting

Let $G$ be a finite loopless undirected multigraph with individually indexed edges labelled by $w:E(G)\to\Gamma$, for an additive abelian group $\Gamma$. Write $\Sigma(G)$ for the set of sums on perfect matchings, with $\Sigma(\varnothing)=\{0\}$ for the graph on no vertices. Fix a known finite subgroup $H\le\Gamma$ of order $h$. Call a graph *admissible* if the difference between any two perfect matching totals belongs to $H$. This includes graphs with no perfect matching. An admissible graph has at most $h$ totals. A single edge label can lie anywhere in $\Gamma$.

**Lemma R (proposed).** Suppose an oracle lists the exact spectrum of any admissible graph with labels in $\Gamma$, returning the empty set when appropriate. Write $S$ for the vertex set called $X$ in [Lemma R](general.md). Let $|S|\le t$ and suppose $J=G-S$ is admissible and has a perfect matching. For $k\ge h$, there is a deterministic reduction that returns $\Sigma(G)$ if it has at most $k$ values and otherwise reports overflow. With $n=2+|V(G)|+|E(G)|+h$, the number of states, transitions and oracle calls is $n^{O(t+1)}$. Each call has graph size polynomial in $n$. Outside the oracle, allow $n^{O(t+1)}(k+1)^{O(1)}$ elementary operations, counting group addition, negation and equality at unit cost. Section 8.7 addresses representations.

**Truncation.** Store a set of at most $k$ actual values or the flag $>k$. Union propagates overflow. In a sumset, an empty factor wins even over overflow. Otherwise an overflowing factor forces overflow because translation by one element of the other factor is injective. This also permits subtracting a fixed charge. We merge only alternatives with identical remaining constraints. No later operation filters a stored set by its values.

The factor depending on $k$ matters for explicit output. Take the bipartite graph with edges $r_i c_j$ for $1\le i\le j\le m$ and $m\ge2$. Give diagonal edges weight zero and the other edges distinct powers of two in $\mathbb Z$. Only the diagonal perfect matching exists. Add two leaves, adjacent respectively to $r_m$ and $c_1$, with weights zero. The leaves force both new edges, so the old graph must cover all its vertices except $r_m,c_1$. Its nondiagonal edges form an increasing path from index $1$ to $m$, with diagonal edges elsewhere. All $2^{m-2}$ choices of intermediate indices yield different totals, even though $t=2$ and $h=1$.

## 8.2. Root and ordinary deletion states

At each node the intact graph, still denoted by $J$, is admissible and matchable. A state has an even deletion set $D$ with $d=|D|\le t$, a required matching $F$ in $J-D$, and an injection $\alpha:F\to D$. At least one endpoint of $f$ must be adjacent in $J$ to $\alpha(f)$. That adjacency only certifies the state and need never appear in a perfect matching. The table returns the totals of perfect matchings in $J-D$ containing $F$. For $d=0$ call the oracle. Handle graphs on at most two vertices directly.

At the root enumerate the possible outside partners $D\subseteq V(J)$ of vertices in $S$, with even $|D|\le |S|$. Enumerate perfect matchings on $G[S\cup D]$ forbidding edges inside $D$. Add their totals by sumset to the entry $(D,\varnothing)$ and take the union. Every perfect matching determines its own $D$. Conversely the two parts can always be combined. This also returns the empty set for odd order.

## 8.3. A barrier and one child per odd component

A graph is bicritical if deleting any two vertices leaves a perfect matching. For a bicritical node go to §8.6. Otherwise find a barrier $B$ of size at least two such that $J-B$ consists of $|B|$ odd components $U_i$, each factor-critical, meaning that deleting any one vertex of $U_i$ leaves it matchable.

For the construction use [Tutte–Berge and Edmonds–Gallai][tutte]. Start with a failing pair and add a set attaining Tutte–Berge equality in the graph without that pair. The deficiency is at least two, and matchability of $J$ bounds the number of odd components by the number of removed vertices. Hence equality holds. From an even component add any one vertex to the barrier, creating at least one odd component. From a non-factor-critical odd component add a failing vertex and an equality set for what remains of that component. If the latter set has size $s$, it yields at least $s+2$ odd components in place of one. In either case the upper bound in $J$ forces equality again. Each step enlarges the barrier.

Make an assignment graph with rows $B$ and columns $U_i$. Each entrance $xv$ from row $x$ to $v\in U_i$ retains its edge identity. Intact perfect matchings use exactly one entrance per column, and every complete assignment extends by factor-criticality. Index columns by reference rows, contract the reference assignment and direct entrances from rows to columns. An entrance is usable in some intact matching exactly when it lies within a strongly connected component (SCC), by alternating cycles. Each SCC has equally many rows and columns. Keep entrances between SCCs for later.

For a usable $xv$, the graph $U_i-v$ is admissible by fixing the rest of a completion through $xv$. Give that assignment edge all corrected costs $w(xv)+\Sigma(U_i-v)$ using the oracle. Each SCC's complete assignments with these options extend with a fixed outside assignment. In $\Gamma/H$ subtract one reference cost per row. All directed cycles then have sum zero by flipping them. Path sums from a root in the SCC are well defined, by appending a common return path. Thus corrected costs modulo $H$ are row plus column potentials. **Any prescribed equal-size row and column subsets within the SCC** therefore give an admissible bipartite graph, including parallel options. The quotient only enters this proof.

For each $U_i$ in SCC $K$ form a single child $J_i$ on $U_i$ and a new vertex $q_i$. Keep the internal edges. At a port $v$ add parallel edges $q_i v$ with all distinct costs in

$$
\bigcup_{xv\ {\rm usable}}
\left(w(xv)+\Sigma(K-\{\text{row }x,\text{ column }i\})\right).
$$

Here $K$ denotes the corrected bipartite graph. Only the raw entrance cost is used at $i$. The other columns pay for their interiors. Every option extends with the same fixed completion of $U_i-v$, so there are at most $h$ distinct costs per port. Every intact child total is an intact cost of $K$. This proves admissibility and matchability of each child without charging any other SCC.

## 8.4. Keeping the deletion budget

Consider a feasible parent solution with $d>0$. Temporarily fix its row-row edges and its entrances. All endpoints must be compatible with $D,F$. Put $b=|B\cap D|$, let $j$ count row-row edges, and let $u_i$ count deletions in $U_i$ plus selected entrances there. Let $\ell_i$ count required edges internal to $U_i$ whose assigned deleted vertex belongs to $B$. Then

$$
u_i\ge1\text{ is odd},\qquad
\sum_i(u_i-1)=d-2b-2j,\qquad
\sum_i\ell_i\le b .
$$

Indeed the unoccupied interior is even, and there are $|B|-b-2j$ entrances. Normally delete $q_i$, the $u_i$ occupied or missing vertices, and the endpoints of the $\ell_i$ required edges. Charge these required edges and the actual entrances separately. Other internal requirements keep their assignments, necessarily in $U_i$. The child deletion count is

$$
u_i+1+2\ell_i\le d+2 .
$$

Excess over $d$ requires equality, so $\ell_i=b$, $j=0$ and every other $u$ equals one. There is at most one such column, by injectivity if $b>0$ and by $d>0$ otherwise. Denote it by $U$ with marker $q$ and SCC $K$. We need to save two deletions.

**A deleted row in $K$.** Its assigned internal edge in $U$ has an endpoint adjacent to $q$, since the witnessing entrance lies within $K$. Retain that edge as required, assigning it to the deleted $q$. Leave its charge in the child.

**No deleted row in $K$.** Every deleted row is assigned to an internal edge in $U$, hence lies in a strict predecessor of $K$. In the union $P$ of $K$ and all its successors every row survives and must go to a column of $P$. Except for $U$, each column receives at most one entrance. Balance forces an entrance from $P$ to $U$, necessarily from $K$.

If there are at least two selected usable entrances to $U$, choose one $xv$. Retain $q,v$ and require a specific copy of $qv$. Assign it to the deleted endpoint in $U$ of a second usable entrance. That endpoint neighbors $q$ and was not in the original $D$. Subtract the chosen copy's fixed cost from the returned set and charge the actual entrances separately. This forced copy encodes occupancy only.

If there is exactly one selected usable entrance $xv$, the count in $P$ is tight. Ignoring extra entrances into $U$ from outside $P$, each column receives one entrance from $P$ and every other column there has no deletion. These assignments stay within SCCs because the induced balanced nonnegative flow on the condensation DAG must vanish. In particular all other columns of $K$ are intact.

* If $xv$ was required, require a copy of $qv$ as above. Its former assigned deletion cannot be in $B$, whose deleted vertices were all assigned internally to $U$. A deletion adjacent to $v$ must therefore lie in $U$. A deletion adjacent to $x$ must also lie there, since $x$ only enters columns of $P$ and the others have no deletions. In this latter case the deletion neighbors $q$. Either way the assignment transfers.
* If another chosen entrance of $K$ was required, its assigned deletion must similarly lie in $U$ and neighbor its row, hence neighbor $q$. Transfer that assignment to a forced copy of $qv$ with the same subtraction rule. No other column of $K$ can have internal requirements, since no available deletion neighbors such an edge.
* Otherwise keep $q,v$ and leave $q$ free. Remove all of $K$ from the outstanding assignment problem. External entrances into $U$ still occupy their endpoints and are paid separately. The child chooses a possibly different port and pays for exactly one compatible assignment of the rest of $K$ through the chosen copy. The other columns have no constraints. Every such choice expands to a valid parent solution and every parent cost occurs. Do not charge the guessed $xv$ again.

In all cases pay once for each row-row edge, each entrance outside a freely reassigned block and each directly removed internal requirement. This includes the external entrances into a freely handled column. Any assignment reused for a forced copy came from an entrance already handled at the parent, so it cannot collide with a retained internal requirement.

## 8.5. Enumerating the remaining assignments

For $d>0$ enumerate the at most $d/2$ row-row edges and the at most $d/2$ columns with $u_i>1$. Also mark columns with deletions or incident requirements. There are $O(d)$ marked columns and only $O(d)$ entrances into them, by the sum in §8.4. Enumerate those entrances and reject inconsistent counts, conflicts, missed requirements and failed assignment certificates. All other columns have no deletions or requirements and need exactly one entrance.

Use §8.4 at the marked columns. In the free case check that the entire SCC is available for its internal assignment, apart from the retained external entrances into $U$. Reject guesses using its rows elsewhere or entering its other columns from outside. The guessed internal entrance to $U$ is released. The argument in §8.4 proves that every feasible solution in this case passes those checks. Otherwise remove only the marked columns and occupied or deleted rows. Apart from balanced SCCs taken out in full, only $O(d)$ rows and columns have been removed. Reject unequal remaining side sizes.

For an unmarked column use the corrected options of §8.3 on internal SCC edges. For an entrance $xv$ **between** SCCs use $w(xv)+\Sigma(J_i-\{q_i,v\})$, with no required edges. This is a child query with two deletions, allowed since $d\ge2$. No intact completion through $xv$ was assumed.

Scan SCCs in topological order. At each prefix store the selected edge identities from prefix rows to suffix columns and the accumulated cost set. The number of crossing edges equals the prefix row count minus its column count in the residual assignment graph before the scan, since there are no backward arcs. It is $O(d)$ by the balanced intact counts. On entering an SCC, account for incoming occupied columns, carry forward edges skipping this SCC, and enumerate the new outgoing edges. Reject endpoint or column collisions. On the remaining equal-size local row and column sets call the oracle on the corrected bipartite graph. Charge outgoing edges, including their column completions, only when selected. Start and finish with empty boundary. Each solution follows such a sequence, and local completions use disjoint columns and available rows, so the converse holds as well.

## 8.6. Bicritical subtrees

On entry pay for $F$ and delete its endpoints. The resulting deletion set $D'$ has size at most $3t$ by the injection. Decompose the **intact** bicritical graph. Give each edge $e$ two nonempty sets $A_e,B_e$ of costs when unused and used respectively, initially $\{0\},\{w(e)\}$. Choices are independent. Unused edges pay even if an endpoint is deleted. A set $Z$ of cancelled edge identities removes these edges and both charges entirely. Initially $Z=\varnothing$.

The intact graph's complete costs differ in $H$, as do costs within any one option set. To implement a query by ordinary graphs replace each uncancelled $uv$ by a path $u,x,y,v$ with private internal vertices. Put the $B_e$ options on $ux$, zero on $yv$ and the $A_e$ options on $xy$, using parallel edges. Retain the internal vertices even when a port is deleted. Perfect matchings realize exactly the two alternatives. Use this construction for an oracle call only after proving admissibility of that query.

### Two-vertex cuts

A bicritical graph of order at least four is connected without a cut vertex. In a disconnected matchable graph deleting one vertex from each of two components leaves odd parts. After deleting a cut vertex, choosing the second deletion in different components would require different unique odd components. Every edge extends to a perfect matching by deleting its ends.

At a cut $\{a,b\}$ split the remaining components into two nonempty shores $X,Y$. Each component has even order and touches both ports. Assign old edges uniquely to shores, with every old $ab$ edge on $X$. Each shore admits an intact matching covering its interior and either neither port or both ports. The first follows from deletion of $a,b$, the second by extending an edge from $a$ into that shore and using parity.

For each shore compute both full lists of these costs, counting only its own old edges and including unused charges. Each list has differences in $H$ by fixing a complementary matching on the other shore. Thus the path construction and the oracle suffice, using only old edges. On $X\cup\{a,b\}$ add a fresh virtual $ab$ edge with $A$ equal to the neither-port list of $Y$ and $B$ equal to its both-port list. Construct the other child symmetrically. Every intact child cost expands to an intact parent cost. Both augmented children are bicritical. After any two deletions in one child, use a parent matching after those deletions. The opposite intact interior occupies zero or two ports by parity, so its effect can be replaced by the virtual edge.

If $Y$ has no internal deletion and no old edge assigned to $Y$ is cancelled, query only the $X$ child with inherited constraints and its virtual edge free. Even a deleted port is handled correctly since the edge must then pay the unused list. The same rule applies with shores exchanged. Otherwise both shores are affected. Enumerate the shore covering each surviving port. In each child delete ports already deleted or assigned to the other shore, retain its old cancellations and **cancel its new virtual edge**. Add the two result sets by sumset and take the union over assignments. Every old edge pays exactly once, including unused ones. The port assignment characterizes all possible gluings.

Use the budget

$$
p=|D'\setminus V(Z)|+|Z|\le 3t .
$$

The free transition preserves it. For an explicit split the new cancellation costs one unit but covers both ports for budget purposes. Interior deletions covered by old local cancellations remain covered. The opposite shore loses at least one charged item, either an old cancellation or an interior deletion uncovered by any cancellation. Otherwise the free rule would have applied. Hence neither child exceeds the parent budget. In particular $|D'|\le2p$ and $|Z|\le p$.

### Leaves and the integral lattice

On at most ten vertices enumerate the endpoint pairings and chosen edge identities, adding all applicable option sets, including unused ones. This includes every Petersen brick with arbitrary parallel multiplicities. The exception is material. In the [example in §6.1 of the constant-weight note][holes], weighting one pentagon of the Petersen graph by one and everything else by zero modulo two gives an intact constant graph. Deleting two nonadjacent vertices of that pentagon permits both residues.

Explicitly write $a_i$ for the outer pentagon in cyclic order, $b_i$ for the inner vertices with edges $b_i b_{i+2}$, and $a_i b_i$ for the spokes, with indices modulo five. A full matching uses one or five spokes. Three would require the remaining pair of indices to be adjacent in both pentagons. Thus the outer contribution is even. Delete $a_0,a_2$. One completion uses spokes $1,3,4$ and $b_0 b_2$. Another uses spoke $1$, $a_3 a_4$, $b_0 b_3$ and $b_2 b_4$.

A larger leaf has no two-vertex cut. It is a 3-connected bicritical graph, hence a brick. By the [Tight Cut Lemma][tight] every nontrivial odd cut has strict slack at the average of the perfect matchings. Every edge is usable, so nonnegativity is strict as well. The [perfect matching polytope description][lattice] then permits small moves both ways in every real direction of degree zero. Consequently each integral degree-zero vector lies in the real linear span of the matching vectors.

There is no Petersen brick in this leaf's tight cut decomposition. By [Abdi and Silina, Theorem 1.2][lattice], every such integral vector is an **integer** combination of perfect matching vectors. Its coefficients sum to zero by taking the degree at a vertex. Parallel copies are covered by the theorem, or one can restore them by swapping copies in a matching containing a representative. The lattice in a general matching-covered graph need not be saturated. The inclusion $2\overline L\subseteq L$ alone would only control twice a cost in $\Gamma/H$ and gives no such conclusion with two-torsion.

Choose $a_e\in A_e,b_e\in B_e$ in the intact leaf. Its complete reference costs have common offset $\sum_e a_e$ and edge increments $b_e-a_e$. By the integer combination argument every integral degree-zero vector has increment in $H$. Any two solutions after the same deletions and cancellations have incidence difference of degree zero when extended by zeros. Their common unused offset omits cancelled edges and cancels in the difference. Changing individual options adds only differences in $H$. This proves admissibility for the path construction at this leaf, without dividing by two anywhere.

## 8.7. Size and representations

Build one decomposition tree independent of the queries. Barrier child orders sum to the parent order and decrease individually. Within a bicritical subtree the orders minus two are additive and each side has at least two interior vertices. Thus the tree has linear size. An old edge is passed to at most one child as an old edge. Each barrier split adds at most $h$ distinct copies per port. Each two-cut adds one virtual edge per child with at most $h$ entries in each list. The graphs and option lists used in the oracle calls have polynomial size. In particular neither an unbounded sequence of marker replacements nor a virtual edge requires a Cartesian product of all earlier lists.

The injection bounds $|F|\le d$. Section 8.5 guesses $O(d)$ identities and stores $O(d)$ boundary edges. The bicritical budget bounds both index sets by $O(t)$. Memoizing by tree node and these data gives the stated exponent without multiplying it by tree depth. Naive pairwise addition and equality tests with early overflow incur polynomial cost in $k+1$ per set operation.

For bit costs, a marker option expands to an actual assignment and internal completions outside its retained column. A partial matching in a child uses at most one edge of its new marker. Expanding that edge meets the retained column only at its port, so successive expansions give a partial matching in the graph at entry to the barrier tree. At a two-cut each option of a virtual edge accounts for precisely the opposite shore's old edge identities. Along a descent the sets of old identities represented by different surviving edges stay disjoint. Thus a chosen total or a charge supplied to the oracle can be written using polynomially many input labels of this invocation. A forced marker subtraction removes its own known option. If needed, recover a concrete representative of an oracle total by repeated edge deletion and exact membership queries. Edge deletion preserves the promise. With polynomial-cost storage, addition and comparison of such signed sums, this accounting also controls the label lengths. No encoding or enumeration of the whole ambient group is needed.

[holes]: https://github.com/fermionoid/deterministic-exact-matching/blob/437bec55d3589f12e4ea5d81da67498deda4eb65/research/holes.md
[odd]: https://github.com/fermionoid/deterministic-exact-matching/blob/437bec55d3589f12e4ea5d81da67498deda4eb65/research/prime-pinning/extensions/reopening.md
[early]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/prime-algorithm.md
[tutte]: https://math.mit.edu/~goemans/18455S20/lecs-matching.pdf
[tight]: https://arxiv.org/pdf/1512.08870#page=1
[lattice]: https://arxiv.org/pdf/2508.15602#page=3
