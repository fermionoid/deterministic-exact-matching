# Covering small linkages and listing exact matching weights

> **Research draft · Awaiting independent review**
>
> The starting point is [Chao Xu's Problem 1, Deterministic Exact Matching](https://chaoxu.prof/pages/open-problems.html). These results extend the [bipartite span argument](span.md) and the [linkage representative construction](gammoid.md). They leave the uniform polynomial-time question for general graphs open. No priority claim is made.

[Illustrated paper](output/pdf/cut-covers.pdf) · [TeX](cut-covers.tex) · [Cut profiles](cut_profiles.py) · [Double-cover algorithm](fractional_span.py) · [Odd blocks](odd_blocks.py) · [Unit tests](test_cut_covers.py) · [Finite checks](verify_cut_covers.py)

## 1. Results

Take a loopless undirected multigraph with integer edge weights in binary. Let $\mathcal A$ be the set of distinct perfect matching totals. Use weight one for red and zero for blue in the red-count problem. If a matching exists, put $D=\max\mathcal A-\min\mathcal A$ and $s=|\mathcal A|$. Write $N$ for input length. We seek all totals, with one matching per total.

**Theorem A.** On Birkhoff–von Neumann graphs there are deterministic algorithms with running times $f(D)\operatorname{poly}(N)$ and $g(s)\operatorname{poly}(N)$, respectively. The polynomial degrees are absolute. The algorithms need neither a supplied parameter value nor a test for membership in the graph class.

Here a graph is Birkhoff–von Neumann (BvN) when its perfect matching polytope equals the nonnegative solutions of the vertex degree-one equations. This includes all bipartite graphs and some nonbipartite ones. The algorithms are correct on arbitrary graphs with parameters measured on the **bipartite double cover** instead. Section 4 gives the precise bounds.

**Theorem B.** A second class allows a stable set $X$ and $m$ disjoint odd factor-critical blocks. Edges lie within a block or join it to $X$. Suppose internal edges are blue and the edges from $X$ to each block have a common color, which may differ across blocks. Put $r=|X|-m$. For $r\ge0$ the red-count problem, including one witness per count, admits a deterministic $f(r)\operatorname{poly}(N)$ algorithm. The partition is supplied. A negative surplus precludes a perfect matching.

Section 5 gives the more general integer-weight version, with time polynomial also in the output size. Already with $r=2$, this class can have unbounded double-cover span and unboundedly many distinct double-cover totals. Theorem A alone would not give the second bound.

**Common ingredient.** With a fixed source set in a digraph, all linkable tuples of length at most $k$ can be covered by a bounded number of products of vertex classes, up to a power of the logarithm of the graph size. Every choice within one product works. This is stronger than just keeping one representative for a specified extension query. The proof only needs cuts for **one terminal at a time**. In the odd-block application we must preserve many different subtuples at once. A separate argument using colorful simplices then repairs the attachment of the odd blocks.

## 2. Single-terminal cuts recover small ranks

Let $S$ be the fixed set of sources of a finite digraph $D_0$ with $n$ vertices. A linkage consists of vertex-disjoint directed paths, counting endpoints and permitting length zero. Pairing is free. Write $\rho(T)$ for the maximum linkage size from $S$ to the set of vertices in a list $T$. The list is independent when $\rho(T)=|T|$, where the right side counts positions. Repeated entries thus preclude independence.

For $W\subseteq V(D_0)$, let $\partial W$ be the vertices of $W$ that are sources or have a predecessor outside $W$. By [the boundary formula and closure argument](gammoid.md),

$$\rho(T)=\min_{W\supseteq T}|\partial W|,\qquad
\operatorname{cl}(T)=\bigcup\{W: W\supseteq T,\ |\partial W|=\rho(T)\}.$$

The union is itself a minimizer. Indeed $|\partial W|$ is the submodular function $|W|$ minus a sum of indicators that a nonsource's entire closed in-neighborhood is contained in $W$. The minimum is the vertex cut value by Menger's theorem. Equivalently $\operatorname{cl}(T)$ consists of vertices whose addition leaves the rank unchanged. It is monotone and idempotent, as also follows by viewing reachability rank as gammoid rank. The boundary $C=\partial\operatorname{cl}(T)$ is a basis of the closure. A maximum linkage to $T$ uses all vertices of $C$, so its prefixes link $C$ itself. We may replace a set by this boundary without changing its closure.

### 2.1 Building the lists

Fix $k\ge1$. For **each vertex** $v$ make a list $\mathcal M_v$ of vertex cuts from $S$ to $v$. Start with $C=\partial\operatorname{cl}(\{v\})$. Record this cut, including the empty cut for an unreachable vertex. At each recorded cut of size below $k-1$, branch on each nonsource $x\in C$. Compute

$$C'=\partial\operatorname{cl}\big(C\cup N^-(x)\big)$$

and continue if $|C'|<k$. We always record the initial cut, including a singleton at $k=1$. Discard repetitions. The rank strictly increases on a branch, since $x$ has a predecessor outside the current closure. Every new closure contains $v$. Every recorded cut therefore separates $v$ from $S$.

The depth, branching and number of distinct vertices in the union of any one list are bounded by functions of $k$. For example $u(k)=k(k+1)^{k+1}$ bounds the last quantity. All lists can be computed in $f(k)\operatorname{poly}(N)$ time using ordinary maximum flows. Removing a recorded cut containing a smaller recorded cut on the same list does not change any minimum below.

**Containment property.** For every closed set $F$ of rank less than $k$ that contains $v$, some $C\in\mathcal M_v$ satisfies $C\subseteq\partial F$.

Start with the initial closure inside $F$. If its boundary $C$ is not contained in $\partial F$, choose $x\in C\setminus\partial F$. This vertex lies inside $F$ and is not a source. All its predecessors belong to $F$. Thus the next closure is still inside $F$, with strictly larger rank bounded by $\rho(F)<k$. In particular this step was included in the search. The process must reach a cut contained in $\partial F$.

**Rank formula.** For every list $T=(v_1,\ldots,v_t)$ of length $t\le k$,

$$\rho(T)=\min_{C_i\in\mathcal M_{v_i}}\left|\bigcup_{i=1}^t C_i\right|. \tag{1}$$

Any union on the right is a separator for $T$. Conversely if $\rho(T)<k$, use the containment property for each entry with $F=\operatorname{cl}(T)$. The union lies in $\partial F$ of size $\rho(T)$. If $\rho(T)=k$ then $t=k$, and the singleton cuts already give an upper bound of $k$.

For example, take three sources $0,1,2$ and all arcs from $0,1$ to the three terminals $3,4,5$. Each terminal initially has its own singleton cut. A test restricted to these three cuts would predict rank three. Growing from any terminal adds the cut $\{0,1\}$. The minimum union now gives the correct rank two, while every pair is still independent.

### 2.2 Products that certify independence

Label the vertices in the support of all lists by different integers of $b=\lceil\log_2(\max(2,n))\rceil$ bits. For a map $h$ keeping a subset of bit positions, give $v$ the profile

$$\mathcal P_h(v)=\{h(C):C\in\mathcal M_v\},\qquad h(C)=\{h(x):x\in C\}.$$

Colors may collide. The minimum union size of the hashed lists never exceeds (1), so a hashed minimum of $t$ certifies independence. The test depends only on the profiles. In particular a passing list uses distinct profiles, since two identical lists admit the same empty or singleton choice, leaving union size at most $t-1$.

Fix any $l$ named vertices, possibly more than $k$. Their lists jointly mention at most $l u(k)$ vertices. One can distinguish any $m$ different binary strings using at most $m-1$ bit positions. Start with none. Choose a differing bit of two strings still identified. This strictly increases the number of classes. Once separated, retaining additional bits is harmless.

Enumerate all masks keeping $\min(b,l u(k)-1)$ bits for $l\ge1$. For some mask all the mentioned vertices have distinct images. Under this one mask the ranks of **every** sublist of length at most $k$ among the named vertices are preserved simultaneously. We may use the actual maximum list support in place of $u(k)$.

For fixed $k,l$ a mask gives boundedly many possible profiles, independent of $n$. For any $t\le k$, take products of $t$ classes whose profile lists pass the test. Each such product contains only independent tuples. With $l=t$ they cover all independent tuples, allowing permutation of positions. One may include all $t!$ orders for an ordered cover.

The number of masks is at most $(1+b)^{l u(k)}$. For any parameter-dependent exponent $a$, a factor $(1+\log N)^a$ is at most a computable function of $a$ times $N$, by maximizing $(1+\log x)^a/x$ over $x\ge1$. In particular a parameter-bounded number of successive applications to different, even adaptively chosen, networks is permitted. Multiply the logarithmic factors **before** absorbing them in the polynomial bound.

### 2.3 The assignment network

Suppose every column of a bipartite graph must be matched into distinct rows, leaving $k$ rows free. Fix any assignment covering all columns, rejecting if none exists. Its free rows are sources. When column $j$ is assigned to row $y$ and is also adjacent to row $x$, draw $x\to y$. Reassigning $j$ to $x$ transfers a vacancy from $x$ to $y$.

A row set can be left free simultaneously precisely when it is linkable. Reassign along disjoint paths in one direction. In the other, take the symmetric difference with the desired assignment, ignore cycles and compress alternating paths. Originally free rows still free in the new assignment may use length-zero paths. We may also add optional columns as terminal sinks with incoming arcs from their neighboring rows. A subset of optional columns can be matched together with all mandatory columns precisely when those sinks are linkable. The same alternating path proof applies.

## 3. Processing signed heights

First suppose each vertex $v$ of an arbitrary graph has an integer height $p_v$. Each edge $e=uv$ has nonnegative integer cost $c_e$ satisfying

$$0\le c_e\le d_e=p_u+p_v,\qquad W=\sum_v p_v.$$

Every perfect matching pays exactly $W$ in the $d$ weights, so $W<0$ rules out a matching. Call edges with $d_e=0$ neutral. All other edges are **positive** in the sense $d_e>0$, even when $c_e=0$. Discard edges of $d_e>W$. We show how to find all attainable $c$ totals with witnesses in deterministic $f(W)\operatorname{poly}(N)$ time.

Process the distinct positive magnitudes $h=|p_v|$ in descending order, then the center of height zero. At magnitude $h$ make rows from vertices at $+h$ and columns from vertices at $-h$. Neutral edges there go between rows and columns. Any positive edge that has not been handled at a higher magnitude and touches this layer must use a row. Its other end is either another row of this layer or a vertex of strictly smaller absolute height. The latter vertex may have either sign.

### 3.1 Passing a choice to a lower layer

Higher layers can impose obligations. Each obligation requires exactly one edge from a recorded list of original edges, all ending at the same signed lower height. For each possible lower endpoint keep just one such edge. The possible upper endpoints all belong to one previously reserved class. We will guarantee that **every** choice of one vertex from each reserved class at that higher layer can be realized jointly. Thus any one representative per lower endpoint suffices.

At the receiving layer represent an obligation by a new mandatory vertex joined to its allowed endpoints. Put this dummy vertex on the side opposite those endpoints. At height zero just add it to the center graph. These new edges carry no further cost. The cost was accounted for when the obligation was made.

At a positive magnitude take the bipartite graph of neutral edges and these incoming dummy edges. Let $k$ be its number of rows minus its number of columns. Reject the branch if $k<0$ or the columns cannot be saturated. Exactly $k$ rows must be set aside for still unprocessed positive edges. They must all be original rows. If $k=0$ just test the ordinary perfect matching and proceed.

For $k>0$ construct the assignment network of Section 2.3. Apply Section 2.2 to its original rows that are endpoints of remaining positive edges. The linkable $k$-sets are exactly the possible rows set aside. For every product in the cover, we get $k$ disjoint row classes with the property that removing **any one row per class** admits completion in this layer. The full input graph is not being partitioned in advance. Each network is computed after the earlier obligations have been chosen.

### 3.2 Using all the classes

Enumerate partitions of the $k$ classes into pairs and singletons.

* For each pair use a positive edge between its two classes here. Try each possible cost $c_e$ and keep one edge of that cost. Its $d_e$ is $2h$.
* For a singleton send an edge to a lower magnitude. Try each possible signed height $l$ and cost $c_e$ of such an edge. All choices have $d_e=h+l$. Make an obligation at height $l$, retaining each possible lower endpoint with one actual edge of this type from the singleton class.

Use only types occurring in the input. Update the accumulated $d$ and $c$ totals, pruning a branch if the $d$ sum exceeds $W$. At zero height check for a perfect matching in the center graph with its obligations. This graph need not be bipartite. Require accumulated $d$ exactly $W$.

**Lifting a branch.** Start from the center matching. Process the layers in reverse order. Every outgoing obligation of the current layer has now selected its actual edge, recorded at the lower end. Together with the fixed paired edges these specify one distinct original row per class. Remove those rows. By the product guarantee the current layer has a perfect matching including its incoming dummy vertices. Choose any such matching. Each matched dummy supplies an actual edge to be used at the next reconstruction steps. This proves soundness and gives original edge indices.

**Why no total is lost.** Follow any perfect matching from the top. Its rows set aside in the current layer are linkable, so some product contains them. The actual pairing of classes and actual types occur among the branches. If an internal edge is replaced by a representative of its type, both chosen rows stay in the correct classes. If a crossing edge is replaced for the same lower endpoint, only its upper row changes. The product property permits all these changes at once. The matching below retains its endpoints and all costs are unchanged. Induct down the layers.

**Time.** Each nontrivial branching layer spends at least one unit of $W$ and at most two classes can be covered per unit. Thus $k\le2W$ on a surviving branch and there are at most $W$ such layers. Stop before constructing an oversized cover if the surplus exceeds $2W$. At a fixed height $h$, $1\le h+l\le W$ leaves at most $W$ possibilities for the signed lower height and $0\le c_e\le W$ bounds the other coordinate. The number of patterns per product is bounded in terms of $W$ alone. Deterministic layers have only one continuation. By Section 2.2 the entire tree has at most a parameter-dependent factor times $(1+\log N)^{a(W)}$ times a polynomial number of nodes. The logarithmic power is absorbable in fixed-parameter time. For $W=0$ ordinary matching suffices.

## 4. The double cover and the two parameters

Take two copies of the vertex set as rows and columns. Replace each undirected edge $uv$ of weight $w_e$ by the two directed entries $(u,v),(v,u)$ of that weight. Keep parallel copies distinct. Let $\mathcal T$ be all totals of perfect assignments on this bipartite graph. First check for a perfect matching in the original graph, since a double-cover assignment alone does not imply one. Assume there is one.

**General graph bounds.** The two parameters are

$$W=\max\mathcal T-\min\mathcal T,\qquad s_* = |\mathcal T|.$$

Each by itself gives a deterministic fixed-parameter algorithm for listing $\mathcal A$ with witnesses.

For the first bound take optimal integral assignment duals for minimizing the directed weights and their negatives. Write $a_v$ for the sum of the row and column dual potentials at $v$ for the first optimization, $b_v$ for the same sum in the second. Apply both orientations of every edge. We get

$$a_u+a_v\le2w_e,\qquad b_u+b_v\le-2w_e,\qquad
\sum_v a_v=\min\mathcal T,\quad\sum_v b_v=-\max\mathcal T.$$

Take $p_v=-a_v-b_v$ and $c_e=2w_e-a_u-a_v$. These satisfy Section 3, and the cost of any perfect matching is $2w(M)-\min\mathcal T$. This proves the $W$ bound. We sort only actual heights, so gaps between large signed weights cause no extra scan.

For the second bound use [the integer compression in Section 9 of the span proof](span.md). Applied to the bipartite double cover, it finds integer arc weights $z_{uv}$ of assignment span bounded only by $s_*$. Equal new totals imply equal old totals. This compression uses ordinary assignment optimization and integer linear algebra, without knowing $\mathcal T$. Give each original edge weight

$$\widetilde w_e=z_{uv}+z_{vu}.$$

On a directed assignment, the new symmetric total is the sum of the compressed totals of that assignment and its reversal. Thus its span on the double cover is at most twice the compressed span. For an original matching, its $\widetilde w$ total equals the compressed total of its two-cycle assignment. Equality of these totals implies equality of the original doubled totals and therefore equality of original weights. Apply the first algorithm and reevaluate witnesses under $w$.

**Why this proves Theorem A.** For every graph, $\mathcal A+\mathcal A\subseteq\mathcal T$ by alternating the edges of two matchings around their union, keeping parallel copies on a doubled pair if necessary. In a BvN graph there is equality. A directed assignment is a spanning collection of directed cycles. If any were odd, assign one half along the edges of each odd cycle, alternate matching edges on even cycles and choose one edge on each two-cycle. This has degree one everywhere but its support has no perfect matching, contradicting BvN. With all cycles even, split them alternately into two perfect matchings of the original graph. A two-cycle contributes one copy to each matching.

It follows that $W=2D$ and $s_*\le s(s+1)/2$. This extends both parameter bounds beyond bipartite graphs. It also gives an alternative proof of the bipartite span bound using only cuts, colorings and ordinary matching.

## 5. Many odd blocks and a small surplus

Let $X$ be a stable set and let the other vertices be partitioned into $m$ nonempty disjoint odd blocks $F_i$, with no edges between different blocks. Each induced graph $G[F_i]$ is factor-critical, meaning that deleting any single vertex from the block leaves a perfect matching there. Singletons are allowed. Call an endpoint inside a block a port when it can be matched to $X$.

We allow integer weights whenever there exist vertex potentials $p_v$ and block prices $\tau_i$ with

$$2w(uv)=p_u+p_v\quad (u,v\in F_i),\qquad
2w(xv)=p_x+p_v+\tau_i\quad(x\in X,\ v\in F_i). \tag{2}$$

The red and blue case of Theorem B uses zero potentials and prices 2 or 0. The code checks the representation. In each block, propagate $p_v$ from one root as a signed root value plus a constant. An odd cycle fixes the root using an equation with coefficient $\pm2$, with even right side. A nonsingleton factor-critical graph is connected and nonbipartite, as follows from parity after deletion. Take zero at a singleton. Recover the remaining $p_x,\tau_i$ by propagation in the bipartite incidence graph. Reject inconsistent equations. A different choice at a singleton is absorbed in its price.

Each matching sends a positive odd number $k_i$ of edges into each block, with

$$r=|X|-m=\sum_i(k_i-1),\qquad
2w(M)=\sum_v p_v+\sum_i \tau_i+\sum_i(k_i-1)\tau_i. \tag{3}$$

If $r$ is negative or odd there is no perfect matching. The **active blocks** with $k_i\ge3$ number at most $r/2$. Their incoming edges use at most $3r/2$ ports altogether. We give a deterministic $f(r)\operatorname{poly}(N+|\mathcal A|)$ algorithm even with arbitrary binary prices. In particular this is fixed-parameter time in $r$ on red and blue inputs.

### 5.1 An assignment with optional ports

Take $X$ as rows and one mandatory column per block, adjacent to all rows having a neighbor in it. Also make an optional column for each port, adjacent to just its actual outside neighbors. If no assignment covers the mandatory columns, a perfect matching is impossible. Otherwise use the assignment network of Section 2.3. It has $r$ sources. When $r=0$ a mandatory assignment suffices by factor-criticality.

For each proposed active block $i$ specify a set $T_i$ of $k_i$ distinct ports such that the graph on $F_i\setminus T_i$ has a perfect matching. Require the surplus identity in (3). Test the following condition.

**All omissions.** For every simultaneous choice of one omitted port from each $T_i$, the remaining $r$ optional columns can be matched together with all mandatory columns. Each mandatory column still has its full original neighborhood.

The condition is necessary for the port sets of a true matching. For each omission, use that omitted port's original outside partner for the ordinary block column and retain all other attachments. For an inactive block take its unique original attachment.

The converse allows **changing at most one port of each proposed active set**. That is enough because (3) depends on the counts only. Section 6 proves it. Simply keeping a single successful omission is insufficient, since a mandatory column may have used a neighbor that cannot replace the particular port omitted.

### 5.2 Avoiding enumeration of block identities

Take one hash from Section 2.2 with rank budget $k=r$ and support count $l=3r/2$. Discard unreachable ports and group the rest by their hashed profiles. A passing simultaneous choice uses **distinct profiles even before the omissions**. Indeed any two proposed ports can be retained together in some omission, since each active set has at least three ports. For a true solution this holds for the hash separating all its active list supports.

For every real block and every odd set of distinct profile indices of size from 3 through $r+1$, test whether the block admits such an exposed set. Add one dummy vertex per index, joined only to ports of that profile in the block. An ordinary perfect matching in this graph gives the required internal completion and an actual port per index. Keep one witness for each positive test.

Enumerate disjoint groups of profile indices, each of the allowed odd sizes, with surplus $r$. For **every** simultaneous omission, compute the minimum union of the remaining hashed lists and require it to be $r$. There are parameter-boundedly many groups, indices per group and omissions, independent of the number of blocks. All choices of actual ports realizing these profiles satisfy the uncompressed all-omissions test. Conversely every genuine solution appears in this enumeration for a suitable hash.

We must still assign distinct real blocks to the groups, without trying all tuples of block identities. Hash the block indices independently by the bit masks of Section 2.2, this time separating at most $r/2$ block names. Give the groups distinct hash colors in all possible ways. For each group keep the blocks of its assigned color with a positive local test. Discard the branch if any group has no option. The lists are now disjoint. Choices of blocks are independent because every unselected block can serve as an ordinary column with its full neighborhood, and the all-omissions test used those same mandatory columns throughout.

Compute the possible sums of $(k_i-1)\tau_i$ by adding the lists of contributions one group at a time, retaining one witness per partial sum. A partial sumset has size at most the final sumset for the branch, since one can append a common suffix of choices. By Section 6 every final total is attainable in the original graph. Thus this dynamic program is polynomial in the number of distinct outputs, even with large gaps or negative weights. Use the constant and division by two from (3) to decode the totals. Both hash families together cost just a parameter-dependent power of $1+\log N$, already accounted for in Section 2.2.

## 6. Why the all-omissions test suffices

### 6.1 One local exchange

Fix an active block with proposed ports $T$ and internal matching $J$ exposing exactly $T$. For any other port $v$, factor-criticality gives a matching $L$ of the block exposing just $v$. In $J\triangle L$ the path starting at $v$ must end at some $u\in T$. Flipping this one path in $J$ exposes exactly $(T\setminus\{u\})\cup\{v\}$. Fix **one** such location $u$ for each alternative $v$.

Create one slot for each $u\in T$. Its ordinary options are the vertices of $X$ adjacent to $u$. Its expanded options also include the outside neighbors of the alternative ports assigned to that location. The union of expanded neighborhoods for this group is the entire neighborhood of the original mandatory column. Inactive blocks have a single slot with the ordinary mandatory neighborhood and no additional options.

If a bijection of slots to $X$ uses at most one additional option per group, every selected group lifts to a feasible set of exposed ports. The local exchange proves this, and all internal completions are disjoint. It remains to prove that the bijection exists.

### 6.2 A grouped Hall lemma

Take a set $X$ of $n$ objects and $n$ slots partitioned into nonempty groups. At slot $p$ let $A_p\subseteq B_p\subseteq X$ be the ordinary and expanded neighborhoods. For each $Y\subseteq X$ and group $i$ put

$$a_i(Y)=|\{p\in i:A_p\cap Y\ne\varnothing\}|,\qquad
e_i(Y)=\mathbf1\{\textstyle\bigcup_{p\in i}B_p\text{ meets }Y\}.$$

**Lemma.** If

$$|Y|\le\sum_i\max(a_i(Y),e_i(Y))\qquad(Y\subseteq X), \tag{4}$$

then there is a bijection using allowed expanded options with at most one choice from $B_p\setminus A_p$ per group.

To see why all omissions give (4), replace one arbitrarily chosen slot of every group by a wildcard with the group's entire expanded neighborhood. For fixed $Y$, minimize its number of neighboring slots over all wildcard positions. A group with $a_i(Y)>0$ can lose one ordinary neighbor, but the wildcard restores one. If $a_i(Y)=0$, it contributes just $e_i(Y)$. The minimum is the right side of (4) since choices across groups are independent. By ordinary Hall, (4) is equivalent to existence of a matching for **each** choice of wildcard positions. This is precisely the all-omissions test for the constructed slots.

### 6.3 Proof using colorful simplices

We give the chain argument explicitly. It is the homological version of [Meshulam's lemma, stated for example by Bludov and Polyanskii, Appendix A, Lemma 15](https://arxiv.org/pdf/2607.01143#page=10).

Make one vertex for every allowed pair $(p,x)$ with $x\in B_p$, colored by $x$. A set is a face of a simplicial complex $K$ if its slots are distinct and it uses at most one additional option per group. **Do not impose distinct colors in the complex.** A face with all $n$ colors gives the desired bijection, since no face has more than $n$ slots.

Work over $\mathbb F_2$ with augmented simplicial chains graded by **face size**. The empty face has degree zero. The boundary of a nonempty face is the sum of the faces obtained by deleting one vertex. The empty face has boundary zero. Write $h(K)\ge j$ if every cycle in degrees strictly below $j$ is a boundary. Thus $h(K)\ge0$ is automatic, and $h(K)\ge1$ just requires a vertex.

Two elementary rules suffice.

1. For a join of complexes on disjoint vertices, the lower bounds on $h$ add. Its augmented chain complex in this grading is the tensor product, since a joined face is the union of the two faces and the boundary deletes a vertex from either side. Over a field split a finite chain complex into a graded homology space with zero differential and two-term pairs with differential the identity. This follows by choosing bases for boundaries, lifting them and extending in the cycle spaces. Tensoring a two-term identity pair with any complex is contractible, by sending the lower copy to the upper and the upper to zero. Thus only the homology spaces contribute, in the sums of their degrees.
2. Suppose $h(K)\ge j$ and attach a new vertex $v$ with cone over a subcomplex $L\subseteq K$ satisfying $h(L)\ge j-1$. This preserves $h\ge j$. Indeed write a cycle of degree $d<j$ as $a+v*b$ with $a$ old and $b$ on $L$. For $d=0$ there is no new term. Otherwise its boundary at $v$ shows $b$ is a cycle of degree $d-1<j-1$. Write $b=\partial c$ in $L$. Adding the boundary of $v*c$ removes the part containing $v$, leaving a cycle in $K$, which bounds there.

Restrict $K$ to colors in any nonempty $Y$. For one group, the ordinary choices form a join of $a_i(Y)$ nonempty discrete sets, one per available ordinary slot. By Rule 1 its bound is at least $a_i(Y)$. Add the additional choices one vertex at a time. Each cone base consists of the ordinary choices at slots other than its own. Previously added choices in this group cannot appear in its link. This base has bound at least $a_i(Y)-1$, so Rule 2 preserves the bound when $a_i(Y)>0$. When there are no ordinary choices but an expanded one exists, the group has a vertex and bound at least one. A group with no vertices contributes only the empty face. Joining all groups, the restriction $K[Y]$ satisfies $h(K[Y])\ge |Y|$ by (4).

Finally construct chains $c_Y$ of degree $|Y|$ on $K[Y]$, with $c_\varnothing$ the empty face and

$$\partial c_Y=\sum_{x\in Y} c_{Y\setminus\{x\}}\qquad(Y\ne\varnothing).$$

The right side is a cycle, because each double deletion occurs twice, and has degree below $|Y|$, so it can be filled. Send each face to its color set if all its colors differ and to zero otherwise. This is a chain map to the simplex on $X$. For a repeated color, either all deletions still have a repetition or the only two contributions agree and cancel. By induction the image of $c_Y$ is the face $Y$ itself. Indeed its boundary is the boundary of that face, and in that degree the simplex on $Y$ has just one basis element with nonzero boundary when $Y\ne\varnothing$. Hence $c_X$ contains a face of all colors. This proves the grouped Hall lemma.

**Construction.** No homology computation is needed. In every active block guess one slot allowed to expand. All others use their original ports. There are at most $\prod_{i:\,k_i>1}k_i$ choices, bounded by a function of $r$. Try an ordinary bipartite matching between the slots and $X$ for each choice. The lemma guarantees a successful one. Use the chosen ports to complete the blocks and verify the original matching. This proves Theorem B.

### 6.4 Why a port change can be necessary

Take the five-cycle $0,1,2,3,4,0$ and three outside vertices $5,6,7$. Let $5,6$ see just $0,1,2$, and $7$ just vertex 3. Use proposed ports $T=\{0,1,2\}$. Their complement has the edge $34$. Any two proposed ports can take $5,6$ while a wildcard takes $7$. Yet the proposed triple itself cannot be assigned. Replacing 0 by 3 leaves $1,2,3$ as the actual exposed set and $40$ as the internal matching. A test insisting on the original three attachments would lose this valid branch.

## 7. Two parameters that need not agree

For $j\ge1$ take $m=4j$ triangles, a stable set $X$ of size $m+2$ and all possible edges between $X$ and the triangles. Color edges inside every triangle blue. Color the outside edges of half the triangles red and of the rest blue. The surplus is two. Each triangle takes one or three outside vertices, so exactly one triangle takes three. The red counts are $m/2$ and $m/2+2$.

The double cover has assignments of totals zero and $2(m+2)$. For zero, send every outside vertex to a blue triangle using two-cycles. Use one outside vertex per blue triangle and give three to $j+1$ of them instead. This uses exactly $m+2$ outside vertices. Pair the two leftover vertices in each singly used triangle and use a directed three-cycle on each untouched red triangle. Exchange red and blue triangles for the other extremum. More generally pick any $2j$ triangles and assign one outside vertex to each, with $j+1$ of them taking two additional outside vertices. Varying the colors of the selected triangles, while keeping which ones receive three fixed in this abstract list, gives at least $2j+1$ distinct totals. Thus both double-cover parameters grow with $m$, even though $r=D=2$.

The example explains why the two algorithms are complementary. The larger question is whether one can work with the true span $D$ or count $s$ on all graphs, including nested odd cuts and weights that vary within blocks. Even such a bound would still require the parameter dependence to be controlled to answer the original uniform polynomial-time question.

## 8. Reproduction and finite checks

From this directory run Python 3.10 or newer with NetworkX 3.x and assertions enabled. Vertex and edge indices start at zero.

~~~python
from fractional_span import CoverMatcher
from odd_blocks import OddBlocks

# Two triangles and one bridge. Every perfect matching uses the bridge.
edges = [(s+i, s+(i+1)%3, 0) for s in (0,3) for i in range(3)]
edges.append((0,3,1))
model = CoverMatcher(6, edges)
assert model.input_width == 2
assert set(model.spectrum()) == {1}

# The five-cycle example in Section 6.4. All attachments have weight 1.
edges = [(i, (i+1)%5, 0) for i in range(5)]
edges += [(x,j,1) for x in (5,6) for j in (0,1,2)] + [(7,3,1)]
result = OddBlocks(8, edges, [range(5)]).spectrum()
assert set(result) == {3}
print([edges[j] for j in result[3]])
~~~

Use `CoverMatcher(n, edges, compress=True)` for the bound in the number of double-cover totals. Compression is intended for few widely separated totals and can be expensive. `OddBlocks` takes a supplied partition, infers the outside set and checks the structure and weights. It raises `ValueError` if those hypotheses fail. The two solvers always return witnesses in the original graph.

~~~sh
python3 -B -m unittest -v test_cut_covers
python3 -B verify_cut_covers.py
~~~

The default verification runs short samples. To repeat a full family add `--family NAME`. Use `--start` and `--stop` for a half-open range of indices.

| Family | Inputs | What was checked |
| --- | ---: | --- |
| `cuts` | 61,440 | Every loopless directed graph on four labeled vertices and every nonempty source set. Compare the rank formula to an enumeration of all vertex sets. Check every transversal of every generated product and coverage of all independent sets up to the budget. |
| `directed` | 1,200 | The same tests on seeded digraphs of orders 5–10. In 800 the rank budget was below the source count. The two families together checked 724,765 ranks and 723,281 product transversals. |
| `four` | 4,096 | On four vertices, each pair is absent or has weight $-1,0,2$. |
| `six` | 32,768 | Every red and blue coloring of the complete graph on six vertices. The double-cover span strictly exceeded twice the original span on 1,020 inputs. |
| `random` | 1,200 | Seeded graphs on four to ten vertices, including signed weights and parallel edges. |
| `wide` | 120 | Large signed shifts with gaps of 40–64 decimal powers. These also test compression. Across the four undirected families, 127,935 witnesses were checked on 38,184 inputs. Every spectrum agreed with recursive vertex pairing. An independent assignment table checked the double-cover spans on matchable graphs. |
| `pentagon` | 32,768 | All possible attachments of three outside vertices to a five-cycle. There were 27,551 matchable graphs. The lifting step changed a proposed port 10,270 times. |
| `odd` | 1,200 | Up to three odd blocks, extra chords, signed prices and shifts. The 816 witnesses include 109 lifts with multiple active blocks. Spectra in both odd-block families were checked by direct pairing. |
| `triangles` | 6 | The family of Section 7 up to 98 vertices. Surplus two and double-cover span up to 52. |
| `hall` | 1,929,501 | Four slots in two groups of size two, all ordinary and additional incidence patterns up to permuting the four outside vertices. All 588,726 satisfying (4) admitted a valid bijection. In 223,443 of them at least one additional choice was necessary. |
| `hall_random` | 6,000 | Two to four groups of size two or three. All 1,747 satisfying (4) passed a separate mask search, including 349 requiring additional options. |

For the exhaustive Hall test, each outside vertex has $3^4=81$ possible incidence patterns by marking each slot unavailable, ordinary or additional. Enumerating multisets of four such rows gives $\binom{84}{4}=1{,}929{,}501$ inputs. The reference search tracks the occupied slots and which groups have spent their one expansion. It shares no topological steps with the proof.

These are finite internal checks. They do not establish the colorful simplex argument at all sizes, the uniformity of the time bounds, or practical performance for large parameters.
