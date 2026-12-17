# From bounded directed-cycle deletion to group-constrained totally unimodular feasibility

**Research draft for independent checking · 17 December 2026**

[PDF](transfer.pdf) · [Sources and AI assistance](README.md)

[Tests and formal scope](verification.md) · [Optimization under an additional hypothesis](conditional-optimization.md) · [Non-strict cases](beyond-strict.md)

[Question](https://github.com/fermionoid/deterministic-exact-matching/issues/3) · [Fixed revision of the motivating draft](https://github.com/fermionoid/deterministic-exact-matching/blob/777ae2817e4f9a86ff0a06b2fe44d5fd02395312/research/fixed-group.md) · [Directed-cycle argument and audit](directed-deletion.md)

## Result and status

The key input is the **structural** assertion below, Theorem 2 of the fixed-group draft. Merely substituting a deterministic matching subroutine into a bounded-depth recursion would leave the depth-four obstacle intact. This note develops a different recursion with a whole graphic or cographic piece at its center. It does not use Lemma 23 of Nägele, Nöbel, Santiago and Zenklusen [NNSZ]. This is an unreviewed proof draft. No priority claim is intended.

**Directed deletion (DD).** For each fixed nontrivial finite abelian group $L$ there is a finite $b_L$ with the following property. Label the arcs of a finite digraph by $L$. If the totals of collections of pairwise vertex-disjoint directed simple cycles, including the empty collection, omit an element of $L$, deleting at most $b_L$ vertices makes the surviving cycle labels generate a proper subgroup of $L$.

**Transfer theorem.** Assume DD for every nontrivial subquotient of a fixed finite abelian group $G$, including $G$ itself. There is a deterministic algorithm, polynomial in the binary input length, to return the attainable elements and one witness per element for
$$
\{\gamma^T x:Tx\le b,\ x\in\mathbb Z^n\},\qquad
T\text{ totally unimodular},\quad b\in\mathbb Z^m,\quad \gamma\in G^n .
$$
Here total unimodularity (TU) means that all square minors are $0,1,-1$. A group-valued linear form uses integer multiples in the group. The algorithm does not need the constants $b_L$ as advice. The companion note gives a proof of DD from the linked directed wall theorem, revisiting the fixed revision.

**Consequence.** Subject to these arguments, this gives deterministic polynomial-time **feasibility and construction** for strictly $\Delta$-modular integer programs for every fixed positive $\Delta$. An arbitrary binary objective is outside the theorem. Nothing in it assumes that $\Delta$ is prime.

### Map of the proof

1. Change to a homogeneous TU kernel in a small integer box. A witness for each residue uses at most $|G|-1$ conformal circuits.
2. Split the column matroid at a weighted centroid. The children meet the center through single elements or triangles. For a triangle, keep the three differences of the common coordinates. A circuit changes them by one unit transfer or by zero.
3. Each child supplies a **table**. Its domain is a plane cut by three intervals. For two entries, any coordinatewise intermediate pair with the same combined coordinates can preserve the combined label. This follows from TU and the presence of all three marker columns.
4. At a graphic center these tables form a flow problem. A directed graph on individual ports encodes simultaneous unit changes. DD pins a bounded number of entire tables. Reopening the pins costs a bounded amount of flow across any prefix of the residual component order. The interiors recurse in a proper subgroup.
5. At a cographic center the tables depend on at most three potentials each. Minimal target assignments in the lattice of feasible potentials have a bounded number of generators, by reserving a few tables and applying a zero-sum argument.
6. Recursive child calls are made once per boundary vector, before solving the center. They involve at most half as many original elements. Recursion inside a graphic center uses the already computed tables and strictly reduces the group order.

### Exactly what fixed-prime pinning would give

For $G=\mathbb Z_p$, DD is equivalent to the **bipartite** part of [prime pinning, Theorem 1](https://github.com/fermionoid/deterministic-exact-matching/blob/777ae2817e4f9a86ff0a06b2fe44d5fd02395312/research/prime-pinning/prime-pinning.tex). Given a digraph, put a zero reference edge between each row and its own column, and an additional edge from row $u$ to column $v$ for every arc $uv$, including separate copies for loops. Permutations are cycle collections completed by zero reference edges. Pinning reference edges forces the remaining cycles to avoid their vertices. If all completions have label zero, every single surviving cycle is zero. Conversely, in a bipartite graph contract a supplied reference perfect matching, subtract its label row by row and apply DD. The only proper subgroup has order one, so fixing the matched edges corresponding to the deleted vertices fixes the total label. Only the bipartite setting is needed. Thus the prime result alone would suffice for **arbitrary fixed prime** $\Delta$, including primes above the old depth threshold.

For composite order, DD allows a genuine residual subgroup. Even disjoint loops of label $2$ in $\mathbb Z_4$ miss odd values, yet forcing the reference total requires deleting every loop vertex. Checking separate prime components is insufficient too. A single row and column with parallel labels $2,3$ attain zero separately modulo two and three but never modulo six. The reserve mechanism and the subsequent proper-subgroup recursion keep a common witness throughout.

## 1. Normalization and proximity

Write $q=|G|$. A TU system with integral right-hand side has an integer point when nonempty, computable in polynomial bit complexity. For instance use nonnegative positive and negative parts and slacks and take a basic feasible solution. Equivalently one can intersect with a sufficiently large integral box of polynomial bit description. For the recursion itself retain the original unrestricted coordinates and slack coordinates. With a feasible reference $x^0$ and $s^0=b-Tx^0$ use
$$
z=(x-x^0,s-s^0),\qquad [\,T\ I\,]z=0,\qquad z_s\ge -s^0.
$$
Only the first coordinates carry group labels, and $\gamma^Tx^0$ is an offset. If $q=1$, ordinary TU feasibility suffices.

The recursive input consists of a TU matrix $M$ with $N$ columns, integral coordinate bounds (possibly infinite), and a linear group label. We translate any prescribed integral right-hand side by an integral feasible point before recursion, so the kernel box contains zero.

**Conformal decomposition.** Every integral kernel vector $z$ is a sum of signed circuit vectors $c^j$ whose entries are $0,\pm1$ and whose signs agree coordinatewise with $z$, vanishing where $z$ vanishes. Indeed the intersection of the kernel with this orthant, restricted to the support, is a pointed cone. An extreme ray has minimal dependent support, since a second independent direction on that support allows a small perturbation both ways. Cofactors of a full-rank restriction give the primitive circuit with entries $\pm1$ on that support. Subtract such a circuit and iterate. Every subsum is in the box between $0$ and $z$.

If there are at least $q$ circuits, two of the first $q+1$ prefix totals in $G$ agree. Remove their nonempty difference and repeat. Each attainable label therefore has a witness with at most $q-1$ circuits. We can clip all bounds to $[-q+1,q-1]$. The decomposition is an existence argument and is never expanded according to the magnitude of an input integer.

## 2. A balanced star and its integer interpretation

We detail the structural interfaces because a small separator in a binary matroid by itself gives neither a bounded flow nor a conclusion about integer labels.

### 2.1 Decomposition used

Take the binary column matroid of $M$ reduced modulo two. All ranks agree with the real ranks by TU. The [constructive marker-tree appendix](marker-tree.md) gives the following form of regular matroid decomposition, using [Seymour](https://web.math.princeton.edu/~pds/papers/regular/paper.pdf) and the star idea of [Aprile–Fiorini][AF].

* Disconnected components are handled separately and combined by addition of their attainable sets. For a connected matroid use a tree of graphic, cographic and bounded-rank pieces. Each edge joins matching copies of a single element or of a three-element circuit. The marker sets in one piece are disjoint. All other elements are called real elements and occur exactly once. A binary vector on the real elements is in the kernel exactly when it extends to local kernel vectors with equal coefficients on matching markers.
* In the graph of each piece treated as cographic, every participating marker triangle is a three-edge bond at a vertex of degree three. Those vertices are pairwise nonadjacent. Pieces of rank at most ten can always be treated separately.
* Give a piece weight equal to its number of real elements. Take a centroid so each component after its removal contains at most $N/2$ real elements. Joining the pieces within each such component gives one child, with its center-facing marker set retained. The marker tree need not itself satisfy the numerical size conventions for proper matroid sums. It suffices to have the binary kernel relation, regular pieces and the stated types of markers.

### 2.2 Gluing over the integers

Use full-row-rank TU matrices for the pieces. For a graph use a reduced oriented incidence matrix. For a cographic piece use a signed fundamental cycle matrix whose kernel is the space of potential differences on the graph. The latter is TU by normalizing an incidence matrix at a forest and taking the dual standard representation. For a fixed exceptional piece one may find a signing by exhaustive search. Orient each participating triangle so that its three columns sum to zero, possible independently since they are disjoint. The single shared column or the first two triangle columns form a basis of the common space $W$. Identify corresponding basis vectors on the two sides. In the triangle case the third column is the negative sum on both sides.

We justify the pushout construction explicitly. Choose column bases of the two pieces starting with the shared basis, and express both matrices in those coordinates. In these coordinates keep the common rows once, put the other rows in separate blocks, and keep the common marker columns once as auxiliary columns with zero real coefficient. The resulting columns represent the binary sum over $\mathbb F_2$ because cancellation of the two common components is exactly extendability by the same marker coefficients on the two sides in the binary cycle spaces. The two representations of a triangle coefficient vector differ by a multiple of $(1,1,1)$.

This construction also represents that matroid over every prime field and over $\mathbb Q$. For a subset of the remaining columns on one side, its span meets $W$ in a space of field-independent dimension by ranks before gluing. In dimension two, if the intersection is a line, over $\mathbb F_2$ it is spanned by a specific one of the three markers. The same marker lies in the span over every field by the rank test, hence specifies the same line. The one-dimensional case is immediate. The dimension of the intersection of the two side spans after gluing is thus field-independent. Subtract it from the sum of their ranks to get the assertion. With the common columns retained, the pushout has full row rank even at a redundant interface. For a subset containing some of these columns, assign those columns to one side in the rank calculation. Every full basis determinant of this integer representation is nonzero over all prime fields and therefore equals $\pm1$. Completing smaller minors by complementary identity columns shows that normalizing by a column basis gives a TU matrix. The procedure can be iterated, normalizing at each join. The unprocessed markers retain their relations. Finally delete all auxiliary columns before comparing with the input. This deletion sets their coefficients to zero and preserves TU.

Reconcile the signs of real elements with the input. Normalize the input and the glued representation at the same column basis, deleting dependent rows first. The two off-basis blocks have the same support and entries in $\{0,\pm1\}$. The ratios of signs on the edges of this bipartite support graph factor into row and column signs. Indeed around each chordless cycle the alternating products agree since its square submatrix has just two determinant terms, which must cancel by TU. All cycles follow by splitting at chords. Propagate signs on a spanning forest, compensating row signs also on the identity columns. Column sign changes are carried into the bounds and labels. This yields a known signed bijection of the integer kernels, with no assumptions about the original orientation.

In particular for center matrix $M_0$ with real columns $E_0$ and child matrices $M_i$ with real columns $E_i$, there are marker vectors $t_i$ such that
$$
M_0[E_0]z_0+\sum_i M_0[S_i]t_i=0,\qquad
M_i[E_i]z_i-M_i[S_i]t_i=0 .
$$
Here $M[S]$ denotes the submatrix of columns in $S$. Integrality of the common components follows from the unimodular coordinate choices. One can combine the subtrees first and then perform the center joins successively, using the preceding sign reconciliation for that order. No projection of an integer lattice onto a nonprimitive basis is being assumed.

### 2.3 Boundary coordinates and their ranges

For one marker take the two-port vector $(t,-t)$. For a triangle take the three-port vector
$$
w=(t_1-t_2,t_2-t_3,t_3-t_1).
$$
It has sum zero and determines the integer representative $t=(w_1+w_2,w_2,0)$. Consistent permutations or overall sign reversals of ports are harmless.

**Claim.** A signed circuit of the glued matroid has at each interface either zero vector or one unit transfer $e_j-e_k$.

If the circuit stays on one side the common component is zero. Otherwise its two parts are independent and their spans meet in a line, by the circuit rank and the binary separation. This line lies in the shared space and is spanned by a marker as above. Adding that marker to one part produces a circuit because the expansion in the independent part is unique and every coefficient is nonzero since the original circuit had full support there. Both primitive circuit vectors have nonzero entries of magnitude one. Thus the common component is plus or minus the marker, giving precisely the claimed transfer. This argument can be applied at each incident edge by gluing the rest first, or by factoring the center equations through that edge. The tree interpretation is independent of the gluing order since the common columns are identified in a tree of spaces. Changing an orientation only changes the corresponding signs.

Consequently we lose no residue if we also impose $|w_j|\le q-1$ at all interfaces at once. We use the **same** short circuit sum from Section 1 at every edge. Every child now needs at most $(2q-1)^2$ recursive calls on $|E_i|$ real columns, one per possible boundary vector. With the boundary fixed, its problem is precisely the child equation with prescribed right-hand side, box and group labels. Keep all labels and one lift per label for each nonempty entry. The child's own subsequent clipping is for solving that fixed entry only. Its returned label set is exact for the box before that subsequent clipping.

### 2.4 The two properties of a table

Write $D$ for the nonempty domain of a child table and $F(w)$ for its nonempty set of possible labels. Empty children cause immediate infeasibility. More generally we will allow at most three ports, a fixed port sum, and fixed or removed coordinates.

**Box property.** $D$ consists of all integral vectors with the specified sum satisfying one interval per coordinate.

**Exchange property.** If $a\in F(u)$ and $b\in F(v)$ and $w$ is between $u$ and $v$ coordinatewise with the specified sum, then there are
$$
c\in F(w),\qquad d\in F(u+v-w),\qquad c+d=a+b .
$$

To prove these properties keep $t_3=0$ in the child equation and the two free marker columns. Besides unit rows the only new bound row required for the ports is $t_1-t_2$. The resulting matrix is TU. A minor using the new row and both free columns expands, up to sign, into a minor using their sum, the negative third marker. With one free column simply expand on the new row. Signs of the two free marker columns are changed together. Introducing the port values explicitly by equations and adding their unit columns preserves TU. The single-marker case is immediate.

Take two feasible lifts and apply conformal decomposition to their difference in this extended kernel. Each projected nonzero step is a unit transfer, since it has entries in $\{0,\pm1\}$ on at most three ports and sum zero. All projected steps conform to $v-u$. With at most three ports a nonzero transfer pattern has only one positive coordinate or only one negative coordinate. Hence **every** intermediate $w$ of the stated sum is obtained by a subcollection of the steps, by taking the prescribed number for each source–sink pair. The complementary subcollection gives $u+v-w$. Both lifted points stay feasible and add to the original pair of lifts. This proves exchange, including for arbitrary labels chosen independently at the endpoints.

For the box property consider the real projection of the bounded lifted polytope. It is integral, and any integral vector in it lifts integrally by TU with fixed ports. Each edge is parallel to a unit transfer. Indeed take integral lifts at the endpoints and the preceding subcollections. The first nonzero step and its complementary point, whose sum equals the sum of the endpoints, lie on the same exposed edge by the face property. In the two-dimensional plane of a given sum the lines parallel to unit transfers are exactly the coordinate-bound lines. A lower-dimensional segment has the same description by fixing one coordinate, and a point is immediate. Thus the coordinate extrema give the domain. No assumption of a rectangular domain in two independently chosen coordinates is needed.

## 3. The graphic center

### 3.1 A flow problem with tables

An oriented triangle in a graph, with columns summing to zero, contributes the three successive differences of its marker values as net incidences at its three vertices, up to order and a common sign. A single marker behaves as one edge. Each real edge of the center is itself a two-port table with a linear label. Loops with unrestricted incidence can be processed separately by a sumset. Thus we have the following problem.

There are nodes $V$ and blocks $i$. Each of the at most three ports $j$ of block $i$ is attached to a node $v(i,j)$. Choose $t_i\in D_i$ and $a_i\in F_i(t_i)$. The sum of port values at node $v$ must equal a given demand $d_v$. Each block has fixed port sum $s_i$. Compute the attainable totals $\sum_i a_i$. The tables obey Section 2.4 and have interval widths bounded by a constant $W$ (initially $2(q-1)$). All sizes below count ports with multiplicity.

Ignoring labels, a feasible reference $t_i^0$ is found by ordinary integral flow, where a hub per block sends its specified sum through the bounded port arcs to the attached nodes. Signed lower bounds can be shifted. If infeasible return the empty set. Choose $a_i^0\in F_i(t_i^0)$.

### 3.2 Reserving complete subgroups

Let the current group be $L$, $m=|L|>1$. Start with $S=\{0\}$. As long as some unreserved block strictly increases $S$ when adding $F_i(t_i^0)-a_i^0$, reserve it and make that addition. Each summand contains zero, so at most $m-1$ blocks are reserved. Mark them. Write
$$
H=\{h\in L:S+h=S\}.
$$
This is a subgroup. At unchanged ports the reserves can realize every offset in $H$, since $0\in S$ and thus $H\subseteq S$. Furthermore, at termination every remaining offset at the reference lies in $H$ because each translate stays inside $S$ and has its full cardinality. If $H=L$ the spectrum is full. Otherwise set $Q=L/H$. All unmarked reference entries are singletons in $Q$. Write bars for projection.

### 3.3 The directed graph on ports

Make a distinct vertex for every unmarked port. Join distinct ports at the same node by zero arcs both ways. For each unmarked block insert the internal arcs
$$
j\longrightarrow k\quad(j\ne k),\qquad
\overline{a-a_i^0}\quad
\text{for every } a\in F_i(t_i^0-e_j+e_k).
$$
An absent entry contributes no arc. Retain parallel choices. All updates below use actual table values.

**Forward test.** Every vertex-disjoint cycle collection in this graph gives a feasible change from the reference with its projected total. To see this, at one block the selected internal arcs have indegree and outdegree at most one per port. Process the internal arcs of that block one by one. Let $x$ be the cumulative displacement already realized at the block and $y$ the next unit displacement. Zero lies between $x$ and $y$ coordinatewise because at each port a positive unit and a negative unit can each occur at most once in the entire list. Hence exchange applied to $t_i^0+x,t_i^0+y$ gives $t_i^0$ and $t_i^0+x+y$ with the same combined label. The first output has the unique projected reference value. The second therefore realizes the sum of the projected increments. Induction starts with the unchanged reference. Thus the net port change and projected increment are realizable at each block. The connector arcs guarantee node balance since their ends attach to the same node. If the directed spectrum is all of $Q$, the still untouched reserves correct any discrepancy in $H$, so the original spectrum is all of $L$.

**Reverse label decomposition.** For every position $t$ of an unmarked block and every $a\in F_i(t)$, the offset $\overline{a-a_i^0}$ is a sum of labels of internal arcs whose transfers conform to $t-t_i^0$ and add to that difference. Indeed exchange the pair $(t_i^0,t)$ into one step away from the reference and the remaining position. Subtract the reference value and iterate. The base case uses the projected singleton. These arcs need not be disjoint. The reverse assertion is used for potentials, not for claiming a cycle packing.

If the original spectrum is proper, DD applied to the directed graph gives a bounded set of ports after whose deletion all cycle labels generate a proper subgroup of $Q$. Mark the entire block of each deleted port, and remove all its ports from the graph. This cannot create new cycles. Let $K$ be the preimage in $L$ of the subgroup generated after these whole-block removals. Thus $H\subseteq K<L$. Conversely any marked set obtained in this way with $K<L$ works for the following exact calculation, even on an instance with full spectrum.

To test a proposed deletion, in each strongly connected component choose paths from a root and use their labels as vertex potentials. The residual arc values after subtracting potential differences generate the cycle subgroup. For one inclusion append a common return path to compare a root path followed by an arc with the root path to its head. For the converse telescope around a cycle. Ignore intercomponent arcs for this test.

### 3.4 Reopening all marked blocks

Suppose the total number marked is $P$. Enumerate full positions and labels on these blocks. Their selections create demands on the remaining nodes for deviations from the reference, of total absolute value at most $3WP$. A marked block is **not** required to stay at the reference. For a remaining block use the signed port deviations $\delta_{ij}=t_{ij}-t^0_{ij}$. They sum to zero at its hub. Use the nodes and remaining hubs as the vertices of a residual digraph.

* insert $v(i,j)\to i$ if the port can decrease from the reference according to its interval,
* insert $i\to v(i,j)$ if the port can increase.

Use coordinate extrema as bounds. A negative deviation sends its magnitude toward the hub, a positive deviation away. The two bounds together with the hub equation are exact by the box property. Let the strongly connected components be processed in topological order.

**Potentials in a component.** A passage from a node through a hub to a node on different ports is exactly an admissible internal unit transfer. Returning on the same port is a zero move. Give a passage the projected increment of a chosen internal arc, now in $L/K$. Any closed walk of passages has zero sum. After omitting zero moves, connect each successive pair of internal arcs at their common original node by a zero connector, or simply concatenate when the port is identical. This is a closed walk in the surviving port graph. It splits into cycles, whose labels vanish in $L/K$. Consequently within each component there are potentials on the original nodes such that every internal transfer from node $v$ to node $v'$ has projected value $\pi(v')-\pi(v)$. One may contract each bidirected connector class in the port graph to see this directly. The original nodes in a hub component are mutually reachable by such passages. Choose arbitrary lifts $\pi(v)\in L$ of these potentials.

**Bounded boundary.** For any prefix of components every crossing port is one-directional and directed forward. Thus the sum of its crossing magnitudes is determined by the imbalance of the prefix and is at most $B=3WP$. At most $B$ arcs have positive flow. This bounds the interface even if there are very many ports of zero flow. It does not bound the length of a path across the component order.

A state records the identities and magnitudes of the nonzero crossing ports, and the label sum already accounted for. Start with no crossing ports and include the marked labels once. For a component keep the passing arcs, use incoming values from the state, and enumerate new outgoing values respecting the bound. At most $2B$ hubs in this component touch nonzero crossing ports. For each such hub enumerate its **entire** table entry including all its internal ports and its label, requiring the prescribed crossing values. This removes any need for a potential formula at a changed boundary block. Deduct all fixed contributions at the original nodes in the component, including any incident nonzero port of a hub in another component. Count a block's label only where its hub is processed.

For all other hubs in the component every external deviation is zero. A fixed port in a different component has no residual arc and also contributes zero deviation. Fix those ports at the reference and drop them. For a remaining position use the new set of labels
$$
a-a_i^0-\sum_{j\ {\rm internal}}\pi(v(i,j))\,\delta_{ij},
\qquad a\in F_i(t_i^0+\delta_i).
$$
These labels belong to $K$ by reverse label decomposition, since all nonzero transfers use only internal ports. The box and exchange properties survive fixing coordinates, translation and subtraction of an affine function. Empty-port blocks have just a set of labels and can be added separately. Recurse on these hubs, with the remaining node demands $d'_v$, in the strictly smaller group $K$. Add back $\sum_i a_i^0+\sum_v\pi(v)d'_v$ for this residual instance. The adjustment depends only on the chosen interface and fixed tables. The residual balance equations are precisely what makes it constant.

Keep all resulting states. End with an empty boundary. Every feasible assignment follows a state sequence, and conversely the common crossing values and local node equations glue any successful sequence. This proves the recursion in both directions. The only potentially long process across components is a dynamic program, not a branching recursion on paths.

### 3.5 Uniformity and cost

For the trivial group return the label zero exactly when the underlying flow is feasible. At a trial budget $b$, enumerate deletion sets of at most $b$ ports. If none yields a proper subgroup, return the entire current group as an **upper bound**. For any found proper subgroup perform Section 3.4 recursively at that same budget. All upper bounds remain supersets by the gluing argument. At any budget at least the maximum DD constant for nontrivial subquotients of $G$, all answers are exact by induction on group order and the forward test.

To avoid knowing that maximum, start at zero and increase the budget. Exclude labels only when absent from a root upper bound. For every remaining unresolved label try fixing the positions of blocks in order, keeping the first position for which the restricted upper bound still contains it. Restriction of a domain to a point retains the entire label set there. At the end use exact sumset dynamic programming to recover and check the individual choices. A failed greedy attempt proves nothing. Retry from the original instance. Retain verified witnesses. At a sufficient budget each greedy attempt for an attainable value succeeds. One can also stop increasing at the total number of ports, when deleting them all is available at every recursive call.

For fixed $b,q,W$, $P\le q-1+b$ and $B\le3WP$. With $s$ the size of the flow instance the enumeration of cuts, states and local transitions per recursion level costs $s^{O(1+b+B)}$ times constants depending on $q,W,b$. There are at most $\lfloor\log_2 q\rfloor$ proper subgroup steps along a branch. Repeated self-reduction adds a polynomial factor. All table operations are on explicit bounded sets. No calls in this section return to the input matroid recursion.

## 4. The cographic center

Let a tension have coordinate $p_v-p_u$ on an arc $u\to v$. Integer tensions have integer potentials by taking path sums from roots. For a marker bond at a vertex of degree three orient its three edges all outward from that vertex. The three marker differences then involve only the three neighboring potentials, because the central potential cancels. The special degree-three vertices have no other edges and form a stable set, so they can be eliminated independently. Conversely any choice of their potentials produces the required representative modulo the constant triangle vector. Single markers and real edges depend on at most two potentials.

We have reduced to integral potential differences with interval bounds and local label sets depending on at most three potentials. Use the coordinate bounds of Section 2.4. In each component of the graph of bounded differences fix a root at zero. Absolute potential values are at most $(q-1)(|V|-1)$ by paths because all differences have been clipped. A label for a fixed local state can be any element of its table entry. In particular no additivity assumption about a chosen representative of that entry is needed.

### 4.1 At most $4(q-1)$ generators

Form Boolean threshold variables $[p_v\ge h]$ over these finite ranges. Include implications from higher thresholds to lower ones and from $[p_v\ge h]$ to $[p_u\ge h-c]$ for $p_v-p_u\le c$, treating the extreme constant thresholds as true or false. Take care also of the lowest, always true, premise. The reverse bounds are handled likewise. Collapse mutually implying literals, propagate forced truths and falsehoods and reject a contradiction. Feasible assignments are exactly ideals of the resulting finite poset, with implied elements below their premises.

Fix a target total and take an inclusion-minimal ideal attaining it, together with one choice of labels. Any subset of the maximal elements can be removed and leave an ideal. For any one potential, its thresholds form a chain, so at most one of those maximal elements can affect it. Each table is affected by at most three deletion bits, even if a bit changes several potentials. Apply the reserve construction of §3.2 to the chosen labels at this ideal. Protect every maximal element affecting a potential of a reserved table. There are at most $3(q-1)$ protected elements. Outside the reserves each reference entry is a singleton modulo the stabilizer $H$.

Suppose at least $|G/H|$ maximal elements are unprotected. For each such element consider removing it alone and choose any labels at the new positions, leaving the reserves unchanged. Record the change in total modulo $H$. Some nonempty collection of these changes sums to zero in $G/H$ by the prefix-sum argument. We claim that removing those elements **together** realizes that sum modulo $H$.

Indeed, distinct deleted maximal elements lower disjoint sets of potentials, because a potential's thresholds form a chain. At any port $p_v-p_u$, the changes made by two disjoint subfamilies are therefore either zero at one side or opposite in sign. Thus the original port vector lies between the two displaced vectors coordinatewise. Apply exchange to those vectors, splitting off the original vector and leaving the combined displacement. The original label is unique in the quotient at every unreserved table. Just as in the forward test of §3.3 this adds the two increments in the quotient. Induction proves the claim. The unchanged reserved positions allow correction of the difference in $H$. This contradicts minimality.

Consequently at most $3(q-1)+|G/H|-1\le4(q-1)$ maximal elements suffice. Enumerate their possible sets, take downward closures and use sumset addition to recover labels and witnesses. This is the main bound. It uses exchange but no Ramsey theorem.

### 4.2 Alternative without exchange

If the same difference domains are supplied with *arbitrary* local label sets, the following weaker bound is enough. Keep the minimal ideal and its deletion bits as above. On every local bit pattern choose an arbitrary admissible label, keeping the original choice at zero. These choices are well defined because every subset deletion is feasible in the unlabeled system. Their total change is a $G$-valued function of the form
$$
f(S)=\sum_{\varnothing\ne I\subseteq S,\ |I|\le3} c_I .
$$
This follows by inclusion–exclusion on each local truth table, without division in the group.

For $h=6q$ let $R_j(a;q)$ denote a finite $q$-color Ramsey number for $j$-subsets with homogeneous set of size $a$. If the number of maximal elements is at least
$$
R_3(R_2(R_1(h;q);q);q),
$$
then passing successively to homogeneous subsets for triples, pairs and singletons gives $h$ elements whose coefficients depend only on the subset size. Deleting all $h$ changes the total by $\sum_{j=1}^3\binom hj c_j=0$ since each binomial coefficient is divisible by $q$. This contradicts minimality. Enumerate ideals generated by fewer than this constant many elements, compute actual label sets by sumset addition, and retain witnesses. Explicit recursive upper bounds from the finite Ramsey theorem can be used in place of exact Ramsey numbers.

This is an extension of the minimal-ideal idea in [NNSZ, Theorem 10]. The dependence on triples is why a direct sum of singleton weights would be inadequate.

## 5. Assembly, bit complexity and the strict case

At a bounded-rank center add the contributions of real columns and entire marker sets by a dynamic program on at most ten row sums and one group label, as in the [appendix](marker-tree.md). At all centers keep the child witnesses indexed by boundary and label. When a center succeeds, replace each chosen table entry by its stored witness. The integer gluing in Section 2.2 and the boundary bound in Section 2.3 prove inductively that no label is invented or lost.

Here is the recurrence in more detail. For a connected instance with $N$ real columns the total sizes $N_i$ of children satisfy $\sum_i N_i\le N$ and $N_i\le N/2$. Empty pieces, if present, simply have constant tables. Each child has at most $C=(2q-1)^2$ calls. Every local solve uses only the completed tables. All work except the child calls is polynomial for fixed $G$. In a disconnected instance process the components separately with no multiplicative enumeration of boundary values. Equivalently, below a connected call subdivide each child's fixed-boundary call into connected components after translating, retaining the same bound $C$ per boundary. Thus on the connected-call tree the cost obeys
$$
T(N)\le C\sum_i T(N_i)+N^{O_G(1)}
$$
up to a group-dependent factor on the second term. Taking an exponent larger than the local degree and with $C\,2^{1-a}<1$ proves a polynomial bound of degree $a$ by induction. There is no self-reduction multiplying costs down the matroid tree.

All matrices may be kept in normalized TU form. After translation and clipping, bounds have magnitude at most $q-1$ and marker right-hand sides use a constant number of small columns. A recursive reference lies in the incoming bounded box. Graph sizes and threshold sets are polynomial. Gaussian elimination, integral TU feasibility, binary matroid ranks, a polynomial-time submodular minimization algorithm and graph recognition all have polynomial bit complexity here. The initial LP, before clipping, is on the actual binary data. A witness is recovered by undoing the polynomial-size translations and signs. This is a polynomial bit bound, not a practical running-time estimate.

For a strictly $\Delta$-modular integer matrix $A\in\mathbb Z^{m\times n}$, assume column rank $n$ and that every nonsingular $n$-row basis has determinant of absolute value $\Delta$. Given $Ax\le b$ with $b$ integral, choose any such basis $B$. The matrix $T=AB^{-1}$ contains all identity rows. Completing any minor by complementary identity rows gives, up to sign, a full minor of $A$ divided by $\det B$, or zero if a repeated row occurs. This proves TU. The required group is
$$
G=\mathbb Z^n/B\mathbb Z^n,\quad |G|=\Delta,\qquad \gamma_j=[e_j].
$$
The target is zero for $y=Bx$ in $Ty\le b$. Conversely a zero-labelled integral $y$ yields the integral point $B^{-1}y$. Smith normal form suffices. Alternatively the image of $y\mapsto\operatorname{adj}(B)y\bmod\Delta$ has exactly the required kernel, and the at most $\Delta$ elements can be generated by closure. All determinants have polynomial bit length. This is the change of basis of [NNSZ, Lemma 8].

**Limits.** For a general $\Delta$-modular matrix only the upper bound on maximal determinants is known. Already a column with entries $2,3$ fails the basis normalization. The feasibility procedure does not implement an arbitrary optimization oracle. Deleting a zero-label subsum from an arbitrary reference can increase cost, a full group spectrum says nothing about minimum prices, and the cographic ideal is minimal by inclusion only. A binary search adding an objective row need not preserve TU or strict modularity.

## 6. A small instance and two failure checks

Consider the interface $0\le t\le2$ with two binary switches $u,s$, $u+s=t$, and label $s$. Its table is $\{0\},\{0,1\},\{1\}$. The proof permits this nonlinear table. The unweighted left constraints
$$
a,b\ge0,\qquad a+b+t\le2
$$
with label $a+2b\bmod 5$ give the three sets $01234,012,0$. The only way to hit 4 is $t=0,a=b=1,u=s=0$. A replacement by a single affine label that matches both endpoints would require the middle value $3$ modulo five, which is absent. Section 3 retains the actual entry. This example uses the switch convention $s=0$ at $t=0$. See also the [paired test](check_h4.py) using the four-row example from [five.md](https://github.com/fermionoid/deterministic-exact-matching/blob/777ae2817e4f9a86ff0a06b2fe44d5fd02395312/research/five.md).

For a port-graph example over $\mathbb Z_5$ take three ports with reference $(0,0,0)$, sum zero and intervals $[-1,0],[-1,1],[0,1]$. Give the reference label zero, the changes $1\to2$, $2\to3$ labels $1,2$, and $1\to3$ labels $\{3,4\}$. To check exchange, note that the only nontrivial rectangle requires $1+2=0+3$ in one direction. In the opposite direction the reference and the direct transfer agree on port 2, so they do not require the two-step split. A path through both unit arcs has label 3, a legitimate choice, whereas a single direct arc may also have label 4. One cannot simply sum the first two arc costs and discard the other possibility. With a return edge of capacity one from node 3 to node 1 of label zero, and zero demands, the totals are $0,3,4$. Node 2 cannot absorb net flow. Deleting the port of that return edge destroys all nonzero cycles. Reopening it at one unit creates one unit of forward flow and recovers both choices.

For a composite-group test over $\mathbb Z_6$, six independent blocks with fixed ports and labels $\{0,2\}$ cover $H=\{0,2,4\}$. A further two-position choice of label zero or one completes the spectrum by projection to the quotient of order two. Separate witnesses for targets modulo two and three would not, in general, give one witness modulo six. Reserving whole blocks at fixed ports is essential to the lifting argument.

## Sources

* [Fixed-group draft, Theorem 2][FG], at commit 777ae2817e4f9a86ff0a06b2fe44d5fd02395312. Its deletion condition and the component-order method motivate Section 3.
* [Aprile and Fiorini, *Regular Matroids Have Polynomial Extension Complexity*][AF], Theorem 6, Lemma 7, Proposition 27 and Appendices B–C. We use the decomposition, not an extended formulation for the IP.
* [Nägele, Nöbel, Santiago and Zenklusen, *Advances on strictly Δ-modular IPs*][NNSZ], especially Lemma 8, Theorem 10, Theorem 16, Lemma 23 and Remark 24. Their randomized feasibility result through order four and their obstruction at depth four motivate the different use of a balanced center.
* [Seymour, *Decomposition of regular matroids*](https://web.math.princeton.edu/~pds/papers/regular/paper.pdf) for the underlying decomposition.

[FG]: https://github.com/fermionoid/deterministic-exact-matching/blob/777ae2817e4f9a86ff0a06b2fe44d5fd02395312/research/fixed-group.md
[AF]: https://arxiv.org/pdf/1909.08539
[NNSZ]: https://doi.org/10.1007/s10107-024-02148-2
