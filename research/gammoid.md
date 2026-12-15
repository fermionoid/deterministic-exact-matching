# Representative tuples in a gammoid and red counts at the matching deficiency bound

> **Research draft · Awaiting independent review**
>
> Motivated by [Chao Xu's Open Problems, Problem 1](https://chaoxu.prof/pages/open-problems.html). The uniform deterministic polynomial-time problem for arbitrary graphs is open. This draft uses a structural parameter and makes no priority claim.

[Illustrated PDF](output/pdf/gammoid.pdf) · [TeX](gammoid.tex) · [Representatives](gammoid.py) · [Matching algorithm](tight_matching.py) · [Flow routine](span_flow.py) · [Tests](test_gammoid.py) · [Finite checks](verify_gammoid.py)

## 1. A matching problem with a sharp lower bound

Consider a loopless undirected multigraph on $2n$ vertices. Distinguish **base edges**, all blue, from **special edges**, each red or blue. Let $H$ be the spanning subgraph of base edges. Put $q=n-\nu(H)$, where $\nu(H)$ is its maximum matching size. Every perfect matching needs at least $q$ special edges. We call equality the deficiency bound, since a maximum matching of $H$ leaves $2q$ vertices uncovered.

**Theorem A.** In deterministic time $f(q)\operatorname{poly}(N)$, list the red counts attained by perfect matchings with exactly $q$ special edges, with one witness per count. Here $N$ is the full input length. The polynomial degree is independent of $q$. One additional ordinary weighted matching test detects when this covers every perfect matching.

For example, take a stable set $B$, a set $A$ of size $|B|+2q$, arbitrary blue edges across the partition saturating $B$ in some matching, and arbitrary red and blue edges within $A$. Declare all edges inside $A$ special. Every perfect matching uses precisely $q$ of them. This allows nonbipartite graphs, with both sides arbitrarily large for fixed $q$.

A square with opposite red edges and opposite blue edges shows why the restriction matters. Put just the blue edges in $H$. Then $q=0$ and the restricted answer is $\{0\}$, while the full graph also has red count 2. The implementation returns a separate `complete` flag. A missing count with this flag false cannot be used as an unrestricted negative answer.

Section 6 extends the algorithm to exactly $q+h$ special edges with running time $f(q+h)N^{O(1+h)}$. For fixed excess $h$ this is still fixed-parameter tractable in $q$. Taking all blue edges as base and only red edges as special does not in general bound the excess or give a uniform algorithm for the original question.

The ingredient is a deterministic way to retain candidate tuples in a single directed linkage problem without computing a numerical representation. Sections 2–4 prove the ingredient. Section 5 applies it to general graphs. Section 7 gives a stronger version for symbolic linear projections that is independent of the matching application.

## 2. One linkage system for every coordinate

Let $D$ be a finite digraph with sources $S$. Paths may have length zero and count their endpoints toward disjointness. For any vertex set $X$, write $r_D(X)$ for the maximum number of vertex-disjoint paths from $S$ to $X$, with arbitrary pairing. Call $X$ independent if $r_D(X)=|X|$. This is the strict gammoid on all vertices. Candidate entries or queries can be restricted to any desired ground set.

For an ordered tuple $T$ of length $t$ and a set $Y$, say $T$ **extends** $Y$ when

$$r_D(Y\cup T)=|Y|+t.$$

This condition includes disjointness from $Y$ and excludes repeated tuple entries.

**Theorem B.** Given an explicit family of costed $t$-tuples and an integer $r\ge t\ge1$, one can deterministically retain a subfamily of size bounded by a computable function of $r$ in $f(r)\operatorname{poly}(N)$ time. For every independent $Y$ with $|Y|\le r-t$, the minimum cost of an extending tuple is preserved, including nonexistence. All coordinates use the **same** gammoid. The source count may exceed the budget $r$. Only order comparisons of costs are needed.

We may take $r\le |S|$ by truncating the budget, returning no tuples if $t>|S|$. The bound here can be very large. For context, [Gurjar et al., MFCS 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/html/LIPIcs.MFCS.2025.54/LIPIcs.MFCS.2025.54.html) study deterministic quasipolynomial representation. [Koana and Kumabe, Theorem 1.5](https://arxiv.org/pdf/2609.29141#page=4) give small representative families for tuples with one coordinate per matroid in a direct sum, using almost multilinear representations. Here the entries of a tuple must be linked simultaneously from one source set. We do not produce an explicit numerical matrix or claim a polynomial kernel.

### Closure and its boundary

For a vertex set $W$ let $\partial W$ be those vertices in $W$ which belong to $S$ or have a predecessor outside $W$. Write $b(W)=|\partial W|$. Then

$$r_D(X)=\min_{W\supseteq X} b(W). \tag{1}$$

Every such boundary meets every $S$-to-$X$ path. Conversely, after deleting a separator take the vertices no longer reachable, including the deleted ones. Their boundary is contained in the separator. Apply Menger's theorem.

The function $b$ is submodular. In its expression as $|W|$ minus the number of nonsources whose whole closed in-neighborhood lies in $W$, each subtracted indicator is supermodular. By uncrossing, minimizers in (1) are closed under union. The largest is precisely

$$\operatorname{cl}(X)=\{v:r_D(X\cup\{v\})=r_D(X)\}.$$

Indeed adjoining a vertex that does not raise the rank gives another minimizer containing it. Conversely any vertex in a minimizer can be adjoined without increasing rank.

For $H_0=\operatorname{cl}(X)$, its boundary $P=\partial H_0$ has $|P|=r_D(X)$ and is a basis of $H_0$. Take a maximum linkage to $X$. Each path uses a distinct vertex of $P$ and the paths saturate $P$. Their prefixes certify independence. Also $r_D(H_0)=|P|$ by (1), so $\operatorname{cl}(P)=H_0$.

A single maximum flow finds $P$. Split each vertex into an input and output joined by a capacity-one arc. Give all other arcs including the superterminal arcs capacity $|V(D)|+1$. After a maximum flow take the residual source-reachable side. It is contained in the source side of every minimum cut, since no residual arc leaves such a side. Its cut consists of split arcs. Deleting the corresponding vertices makes a superset of $X$ unreachable, and this set includes $H_0$ because the cut at $P$ already makes $H_0$ unreachable. By (1) and maximality it equals $H_0$, with boundary exactly the returned cut.

For clarity, the elementary span arguments below can use the following symbolic representation. Give independent variables to the arcs in the adjacency matrix $A$, let $K=(I-A)^{-1}$ over the rational function field and put $\gamma_v=K[S,v]$. The column rank on $X$ is $r_D(X)$. For a lower bound specialize just the arcs of disjoint simple paths to 1, all others to 0. The indicated minor is a permutation matrix. For the upper bound split every walk at its first vertex of a minimum separator. The walk matrix factors through that separator. This argument also covers cycles in the graph, since expansions are formal at zero. In particular closure is ordinary linear span restricted to the vertex columns.

## 3. Bounded lists of deletion sets

Ignore dependent tuples. For each nonempty set $J$ of coordinates of an independent tuple $T$ let $k=|J|$. Start a search with $Q=T_J$, viewed as a set. At each node compute $C=\partial\operatorname{cl}(Q)$.

1. If $|C|\ge r$, stop this branch.
2. Record all $D_0\subseteq C$ of size $|C|-k+1$.
3. For each nonsource $x\in C$, branch by replacing $Q$ by $C\cup N^-(x)$, where $N^-(x)$ is the set of predecessors of $x$.

The new closure contains the old one because $C$ is its basis. Rank increases strictly, since $x$ has a predecessor outside the old closure. Thus the tree has depth at most $r-k$, branching at most $r-1$ before stopping. The algorithm may skip children that would already have rank at least $r$. Every recorded deletion destroys linkage of $T_J$ in $D-D_0$. Indeed $C$ separates $T_J$ from $S$ and fewer than $k$ of its vertices survive. If a terminal is deleted we also count that as failure.

For each recorded $D_0$, put the label $(I,D_0)$ on $T$ for **every** coordinate superset $I\supseteq J$ with $|D_0|\le r-|I|$. Thus the label certifies that $T_I$ cannot be linked after deleting $D_0$. Write $\mathcal L(T)$ for the set of all labels. Its size is bounded by a function of $r$ alone. The algorithm may discard a deletion containing a smaller recorded one at the same $J$.

**Growth lemma.** Suppose $F$ is closed, contains $T_J$, has rank at most $r-1$ and has boundary $P\cup B$ with $P\cap B=\varnothing$ and $|B|=k-1$. Then some recorded deletion for $J$ is contained in $P$.

**Proof.** Trace a branch with $\operatorname{cl}(Q)\subseteq F$, true at the root. If $|C\setminus P|<k$, choose $|C|-k+1$ elements of $C\cap P$ in Step 2. Otherwise at least one $x\in C\setminus P$ is outside $B$. This $x$ is inside $F$ but outside its boundary, so it is a nonsource and every predecessor is in $F$. The branch at $x$ preserves the invariant. Rank grows and cannot reach $r$ under the invariant, so the first case must occur.

For example take sources $0,1,2,3$ and all arcs from $0,1,2$ to $4,5$. For the pair $(4,5)$ the initial boundary is just $\{4,5\}$. Growing through either vertex exposes the boundary $\{0,1,2\}$. The algorithm now records $\{0,1\}$, a deletion disjoint from the pair that still prevents linking it. The first cut alone would miss this obstruction.

## 4. Why the labels suffice

For $1\le t\le r$ define

$$B(r,0)=0,\qquad B(r,t)=2^{r-t}-1+(r-t)B(r,t-1).$$

Fix an independent query $Y$ and a successful witness $X$ of length $t$ with $|Y|+t\le r$. We will exhibit at most $B(r,t)$ forbidden labels with two properties.

* None occurs on $X$.
* Every independent $t$-tuple $T$ failing to extend $Y$ has at least one forbidden label.

The algorithm does not need to know $Y$, $X$ or the forbidden labels. The witness is allowed to determine the forbidden list. The same argument works on a subset $I$ of the original positions, with all labels indexed in those original positions.

Set $p=|Y|$, $H_0=\operatorname{cl}(Y)$ and $P=\partial H_0$. At this node forbid $(I,D_0)$ for every nonempty $D_0\subseteq P$, at most $2^{r-|I|}-1$ labels. The witness $X_I$ extends $P$ because $P,Y$ span the same flat. In any linkage to their union, paths to $X_I$ avoid $P$, whose vertices are occupied as endpoints of the other paths. Thus none of these labels occurs on $X$.

To prepare the children, for every nonsource $y\in P$ fix one predecessor $v_y\notin H_0$. Fix an index $i_y\in I$ with

$$v_y\notin \operatorname{cl}(Y\cup X_{I\setminus\{i_y\}}). \tag{2}$$

Such an index exists. Modulo the span of $Y$, the witness columns are independent. The intersection of the spans omitting one column at a time is zero, while the image of $\gamma_{v_y}$ is nonzero. For $|I|\ge2$, include the recursively obtained forbidden labels for the witness projected to $I\setminus\{i_y\}$ and query $Y\cup\{v_y\}$. The query is independent and the projected witness succeeds by (2). There are at most $p\le r-|I|$ children, proving the stated bound and avoidance by $X$.

Now let $T_I$ fail. Choose an inclusion-minimal nonempty $J\subseteq I$ such that $T_J$ fails, and put $k=|J|$. Then

$$F=\operatorname{cl}(Y\cup T_J)
=\operatorname{cl}(Y\cup T_{J\setminus\{i\}})\quad(i\in J),
\qquad r_D(F)=p+k-1.$$

Indeed every one-element omission succeeds and the full tuple does not raise that rank further.

* If $P\subseteq\partial F$, apply the growth lemma with $|\partial F\setminus P|=k-1$. It gives some $D_0\subseteq P$ recorded for $J$. Its size is at most $p\le r-|I|$, so the label $(I,D_0)$ occurs and is forbidden.
* Otherwise choose $y\in P\setminus\partial F$. Since $H_0\subseteq F$, this vertex is internal to $F$, cannot be a source, and has all predecessors in $F$. In particular the independently fixed $v_y$ belongs to $F$. Here $k\ge2$, since a failed singleton gives $F=H_0$. If $i_y\in J$, the displayed closure identity shows that the surviving part of the core fails for $Y\cup\{v_y\}$. If $i_y\notin J$, the whole failed core remains. Either way the corresponding child supplies a forbidden label.

This proves the two properties. The second case is essential. With sources $0,1,2$, arcs $0\to3,1\to3$ and query $Y=\{3\}$, the tuple $(1,0)$ remains linkable after deleting 3 but fails to extend $Y$. For the successful witness $(2,0)$, take predecessor 0 of vertex 3 and omit the second position. The resulting query $\{3,0\}$ separates singleton 2 from singleton 1.

**Selecting representatives.** Order the family by increasing cost with a fixed tie break. On the current list record the first tuple. Branch on each of its labels, dropping every tuple carrying that label. Stop at empty lists or after recording at depth $B(r,t)$. The number of children per node is bounded by the size of a signature, hence by a function of $r$. Repetition of a banned label is impossible along a branch.

For any query with a solution let $X$ be the first successful tuple. Follow a branch banning a forbidden label of each unsuccessful first tuple. The original $X$ survives. Within the depth bound the first tuple must succeed and cannot be more expensive than $X$. This proves Theorem B. The procedure is deterministic and only needs ordinary vertex flows and operations on finite lists.

The implementation can keep an entire small list instead of branching if its length is at most the remaining depth plus one. It merges states with the same remaining rows when one has at least as much remaining budget. It also keeps just the first tuple per identical closed span before searching. These reductions preserve the guarantee. For singleton tuples a greedy independent basis in priority order, stopped at rank $r$, suffices.

## 5. From exposed vertices to a matching algorithm

We use the [Gallai–Edmonds decomposition](https://courses.grainger.illinois.edu/cs586/sp2022/main.pdf#page=109) of the base graph $H$. Write $D_H$ for vertices missed by some maximum matching of $H$, $A_H=N(D_H)\setminus D_H$ and $C_H$ for all other vertices. We can find $D_H$ by deleting one vertex at a time and comparing maximum matching sizes.

Each component of $H[D_H]$ is factor-critical. Every maximum matching covers $C_H$ internally, matches each vertex of $A_H$ to a distinct factor-critical component and leaves one arbitrary vertex uncovered in each unused component. Conversely any assignment of $A_H$ to distinct neighboring components can be completed, with any desired one exposed vertex per unused component. Delete the endpoint already used, or the vertex to expose, and match the remainder of that component. The number of unused components is $2q$.

Make a digraph on the factor-critical components. Take a fixed maximum matching of $H$ and write $j(x)$ for the component assigned to $x\in A_H$. Use the $2q$ unused components as sources. For every other component $i$ adjacent to $x$, add arc $i\to j(x)$. Its meaning is that moving $x$ to a free component $i$ frees $j(x)$.

A set of components can be made simultaneously unused exactly when it is linkable from the sources. In one direction, reassign along disjoint paths. Each step uses a distinct $x$, determined by its destination. In the other, take the symmetric difference of the initial and desired assignments in the bipartite incidence graph between $A_H$ and the components. Ignore cycles, direct the alternating paths from originally unused to newly unused components and compress each two-edge step into an arc. An already unused target can use a length-zero path.

For $q>0$ map each special edge to the pair of components containing its ends, discarding edges with an end outside $D_H$ or with both ends in one component. Retain representatives separately for the red and blue pairs with rank budget $2q$. In any solution attaining the deficiency bound, the endpoints of the $q$ special edges are precisely the $2q$ exposed vertices of a maximum base matching. Their components are distinct and jointly linkable. Replace each special edge in turn by a retained edge of the same color, querying the other $2q-2$ components. The joint linkage survives every replacement. It still gives a maximum matching exposing the specified original endpoints.

Enumerate the $q$-subsets of the two representative lists, testing independence of their combined endpoint lists. At success find an ordinary matching of the base graph on the remaining vertices and record its union with the special edges. The list sizes depend only on $q$, so this proves Theorem A. Handle $q=0$ by ordinary matching. For the completeness test maximize the number of special edges among maximum-cardinality matchings in the full graph. With a perfect matching present, the restriction is automatic exactly when that maximum is $q$.

## 6. A bounded excess above deficiency

For a requested total of $t=q+h$ special edges, temporarily complete the graph by adding a special filler edge of cost one on every pair. Give the actual special edges cost one and all base edges cost zero. In this relaxation the minimum cost is exactly $q$, since any maximum matching of $H$ can be completed by arbitrary filler pairs. We never return filler edges.

Suppose $h>0$ and fix a true solution $M$. As in the [optimal-face argument of El Maalouly et al., Theorem 9](https://arxiv.org/pdf/2506.22619#page=8), there is a set of one or two edges of $M$ whose simultaneous prescription strictly increases the relaxed minimum. Indeed, $M$ violates an equality tight on the minimum face. Either it uses an edge absent from every optimum or it uses at least three edges of an odd cut crossed once by every optimum. Require that edge or two of the crossing edges respectively. This uses Edmonds' perfect matching polytope description. Parallel copies retain separate coordinates.

Try all such one- and two-edge choices among **actual** edges. Discard intersecting choices. After prescribing a set using $a$ special edges, delete its endpoints and recompute the residual deficiency bound $q'$. The new relaxed total minimum is $a+q'$. Keep only branches with $a+q'>q$ and $t-a\ge q'$. Every true solution survives in at least one branch and the excess strictly decreases. A pair containing an improving singleton is covered by that singleton's branch. At excess zero use Theorem A. Add back the prescribed red count on return. This proves the claimed $f(t)N^{O(1+h)}$ bound, taking a monotone envelope of the parameter function.

## 7. Extension to symbolic projections

The previous sections require only ordinary linkage queries. There is a stronger retention property for the same signatures. Use the full source dimension $r=|S|$. Include a loop at every vertex, with an independent variable just like every other arc. This leaves all linkages intact. Use the walk matrix $K$ of Section 2 over $\mathbb F=\mathbb Q(x_e:e\in E(D))$. For each linear map $L:\mathbb F^r\to\mathbb F^t$ consider the test

$$\det(L\gamma_T)\ne0, \tag{3}$$

where $\gamma_T$ is the matrix of the $t$ named columns, in order, and the determinant is of their $t$-by-$t$ image. The entries of $L$ may themselves depend rationally on all arc variables.

**Theorem C.** With the same signatures as before but a larger depth bound, the algorithm preserves a cheapest passing tuple for every such $L$ simultaneously. It need not receive $L$ or evaluate any symbolic entry. It suffices to use

$$B^*(r,0)=0,\qquad B^*(r,t)=B(r,t)+3^{r+t}B^*(r,t-1).$$

In particular this is a claim about nonvanishing over the symbolic field. It does not certify ranks after an arbitrary numerical substitution.

### 7.1 Reducing failed tests to lower dimensions

Fix $L$ and a successful tuple $X$, so $L$ has rank $t$. Let $H_0=\{u:L\gamma_u=0\}$. Take a basis $Y$ of its vertex columns, of size at most $r-t$. The witness extends $Y$. Apply Section 4 to get at most $B(r,t)$ labels blocking all tuples that fail to extend $Y$.

For any remaining failure $T$, choose nonzero left and right null vectors $\lambda$ and $d$ of $L\gamma_T$. Write $\lambda$ as a row and set

$$b=K[:,T]d,\qquad z=b[S]=\gamma_T d,\qquad a_v=\lambda L\gamma_v.$$

Since $T$ extends $Y$, its columns are independent modulo the span of $\gamma_{H_0}$. In particular

$$z\notin \operatorname{span}\gamma_{H_0}. \tag{4}$$

We show that all these $\lambda$ belong to the union of at most $3^{r+t}$ proper hyperplanes of the form $\lambda L\gamma_v=0$ for fixed $v\notin H_0$. The selected hyperplanes may depend on $L$ but are common to all failures under consideration.

For each hyperplane take a matrix $U$ whose rows are a basis of it. Then $UL$ has rank $t-1$. Fix $t-1$ positions of $X$ on which $UL$ passes the lower-dimensional test, possible because $L\gamma_X$ is invertible. Whenever $\lambda$ belongs to this hyperplane the rows of $UL\gamma_T$ are dependent, since $\lambda$ is a nonzero combination of the rows of $U$ and $\lambda L\gamma_T=0$. The same positions of $T$ thus fail the smaller test. For $t=1$ no hyperplane contains a nonzero $\lambda$.

Applying the induction hypothesis to each smaller test gives the recurrence for $B^*$. All position tags are inherited from the full tuple. The same argument as in Section 4 now retains the cheapest passing witness. It remains to prove the hyperplane bound.

### 7.2 A bounded-degree system independent of the tuple

For every arc $e:v\to u$ define a bilinear polynomial in the $t+r$ scalar unknowns $\lambda,z$,

$$G_e(\lambda,z)=-\lambda(\partial_{x_e}L)z.$$

All arc variables are elements of the coefficient field here. At our failed tuple, differentiating $\lambda L\gamma_T d=0$ eliminates the derivatives of $\lambda$ and $d$ by the nullspace equations. Since $\partial_{x_e}K=K[:,v]K[u,:]$, we get

$$G_e(\lambda,z)=a_v b_u. \tag{5}$$

Fix one distinguished loop $l_v$ at each vertex. The following equations concern only $\lambda,z$. They are independent of the tuple and have total degree at most three.

* For any arcs $e:v\to u$ and $e':w\to u$ with a common head, impose $a_wG_e=a_vG_{e'}$.
* For $e:v\to s$ with $s\in S$, impose $G_e=a_v z_s$.
* For each $v$, impose $G_{l_v}=\sum_{e:v\to u}x_eG_e$, summing also over the loops.

The first two rules follow from (5). For the last, the difference is $a_v((I-A)b)_v$. The vector $(I-A)b$ is supported on $T$ and $a_v=0$ there by the left null equation. All failed tuples under consideration therefore give points on this same algebraic set.

### 7.3 Bounding the number of components

Embed the rational function field in $\mathbb C$ by assigning algebraically independent complex numbers to the finitely many variables. This is an injective field map used only after formal differentiation. No search for such numbers is required. An affine algebraic set in $m$ variables defined by any finite list of equations of degree at most three has at most $3^m$ irreducible components. For completeness, use the [affine Bézout inequality with degree summed over components](https://arxiv.org/pdf/1304.5214#page=3). Start from affine space, and assign to each current irreducible component $W$ the weight $3^{\dim W}\deg W$. Intersect successively with the equations. Components lying in the next hypersurface keep their weight. Every other surviving piece drops dimension by at least one and the sum of its component degrees is at most three times the old degree. Discarding repeated or contained pieces only decreases total weight, initially $3^m$. Each final component has weight at least one.

Consider a component on which none of the linear forms $a_v$ for $v\notin H_0$ vanishes identically. On a dense open subset all these forms are nonzero at once. For each vertex $u$ with some incoming arc $e:v\to u$ from outside $H_0$, set $\widetilde b_u=G_e/a_v$. This is well-defined by the first equation. All vertices outside $H_0$ have such an arc by their distinguished loops. For vertices with no such arc set $\widetilde b_s=z_s$ at sources and zero elsewhere.

The second equation gives $\widetilde b[S]=z$ in every case. For $v\notin H_0$ divide the last equation by $a_v$ to obtain $((I-A)\widetilde b)_v=0$. It follows that $\widetilde b$ is a combination of the columns of $K$ indexed by $H_0$, hence $z\in\operatorname{span}\gamma_{H_0}$. This last linear condition is closed and holds on the entire component. At points defined over the original field the same span membership holds there, since extending the field does not change matrix ranks. Such a component cannot contain a point satisfying (4).

Every remaining component lies in $a_v=0$ for some $v\notin H_0$. Choose one such vertex per component. Each corresponding hyperplane in $\lambda$ is proper and defined over the original field. There are at most $3^{r+t}$ of them. This establishes the bound and proves Theorem C.

## 8. Reproduction

Use Python 3.10 or newer in this directory. The linkage routines need only the standard library. For the general-graph matching application and the combined tests use NetworkX 3.x.

~~~python
from gammoid import Gammoid
from tight_matching import shore_example, special_spectrum, tight_spectrum

net = Gammoid(6, [(x, y) for x in range(3) for y in (4, 5)], range(4))
assert not net.extends((4, 5), (0, 1))
assert net.extends((2, 3), (0, 1))
assert ((0, 1), frozenset({0, 1})) in net.signature((4, 5))

n, edges = shore_example(2)
answer = tight_spectrum(n, edges)
assert answer.complete and sorted(answer.witnesses) == [0, 2, 4]

# Tags are 0 for a blue base edge, 1 for a special red edge,
# and 2 for a special blue edge. Input edge indices start at zero.
edges = [(0, 1, 0), (2, 3, 0), (0, 2, 1), (1, 3, 1)]
assert not tight_spectrum(4, edges).complete
assert special_spectrum(4, edges, 2) == {2: (2, 3)}
~~~

In `shore_example(2)` each of eight base triangles must expose an odd number of vertices. At most two vertices can be used externally. The edges leading to the next triangle share their destination, and so do all incoming edges. Thus exactly one endpoint per triangle is exposed. Contracting the triangles leaves two squares with alternating colors. Each contributes zero or two red edges. The 24 special edges reduce to eight representatives.

~~~sh
python3 -B -m unittest -v test_gammoid
python3 -B verify_gammoid.py
~~~

For the larger checks run the following families separately. The options `--start` and `--stop` select a half-open interval of indices.

~~~sh
python3 -B verify_gammoid.py --family small
python3 -B verify_gammoid.py --family larger
python3 -B verify_gammoid.py --family boards
python3 -B verify_gammoid.py --family planted
python3 -B verify_gammoid.py --family structured
python3 -B verify_gammoid.py --family projection
~~~

### Evidence and limits

* The small family covers every loopless digraph on four labeled vertices and every nonempty source set, $4096\cdot15=61{,}440$ combinations. Add 2,000 seeded instances on five to nine vertices, including 1,213 with budget strictly below the source count. A separate calculation minimizes (1) by enumerating vertex sets. The two families checked 1,007,040 closures and 559,842 minimum-cost extension queries. Across 2,205,205 witness and query choices, every good witness avoided its constructed forbidden labels. Every one of 5,719,181 comparisons against a failed tuple found a common label. The smaller family tests all ordered independent candidate tuples against all allowed independent queries. The larger family samples them.
* The graph check takes all 4,096 four-vertex graphs with each pair absent, base, red or special blue. Another 2,400 seeded inputs include larger graphs and parallel edges. A vertex-subset recurrence checks all pairs of special and red counts. The two families checked 12,234 restricted spectra, including 5,738 queries above the deficiency bound, and verified 11,673 matching witnesses by input edge index. On 1,440 of the four-vertex graphs and 1,679 of the seeded graphs the restriction to the bound missed some unrestricted red count. This is why the flag matters.
* The smaller graph checks did not need the full label search after collapsing repeated spans. Six additional complete bipartite base graphs with special edges on the larger side exercised that search at depth 17. They reduced 294 eligible input pairs to 216 representatives and gave 18 checked witnesses, covering counts 0, 1 and 2 in each graph.
* For 1,000 numerical examples over the field of order 1,000,003, choose a moving two-row projection annihilating a combination of two endpoint columns. The check uses the quotient rule for that projection, testing 57,702 products from (5), 8,997 balance equations and 401,382 common-head equations. These checks cover intermediate formulas only. The algebraic geometry argument and the quantifier over all projections require mathematical review.

The worst-case search is intended as a parameter bound. For a small family the implementation may keep every eligible tuple. No claim of practical performance at large rank is made.
