# Hitting walks of a prescribed weight

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

This strengthens the [layered flow and rank tests for matching extensions](layered.md).

[PDF](output/pdf/walks.pdf) · [TeX](walks.tex) · [Integer algorithm](ascent.py) · [Finite groups](group_walk.py) · [Verification](verify_walks.py) · [Tests](test_walks.py)

## 1. Three results

A digraph has internal vertices, sources $S$ and sinks $T$. No arcs enter a source or leave a sink. Loops and parallel arcs are allowed. An extension consists of a simple path from any source to any sink and some simple cycles, with all parts mutually vertex-disjoint. Costs add over arcs. A walk may revisit vertices and pays with multiplicity.

The equivalent bipartite graph has mandatory and optional rows and columns. Each internal vertex gives a mandatory pair with a zero diagonal edge. Sources are optional rows and sinks are optional columns. Arcs go from rows to columns. Cover the mandatory vertices and exactly one optional pair. Conversely, given a zero-cost perfect matching of the mandatory part, contract it first.

**Theorem 1.** For nonnegative integer costs and target $d$, a deterministic algorithm polynomial in the input length and $d$ either constructs an extension of cost $d$ or finds at most

$$K(d)=\sum_{r=0}^{d-1}(d-r)(r+1)^2=\frac{d(d+1)^2(d+2)}{12}$$

vertices of the **original graph** meeting every source-to-sink walk of cost $d$. Endpoints are deletable. If there is no solution the [layered flow](layered.md) satisfies $\nu_d\le(d+1)K(d)$. This improves a degree-nine bound to degree five. For $d=1$ there is a stronger bound $\nu_1\le1$. A small cut alone cannot certify infeasibility since a solution may spend part of the cost on cycles outside the path.

**Theorem 2.** Let $A\subseteq[0,d]$ consist of attainable costs in this interval for matchings on mandatory vertices alone. If the target $d$ is unattainable for extensions, all columns of the [transfer coefficients](layered.md) $P_{d-h}$, $h\in A$, together span a space of dimension at most $d(|A|-1)$. The same holds for rows. The general-graph Pfaffian bound is twice this. Taking $h=0$ recovers the quadratic rank bound using differentiation and linear algebra alone.

**Theorem 3.** For costs in a fixed finite abelian group $\Gamma$, if an extension total $g$ is missing, a bounded number of vertices depending only on the group hits every source-to-sink walk of sum $g$. When the attainable sums of internally disjoint cycle collections form a subgroup, at most $|\Gamma|(|\Gamma|-1)$ vertices suffice. The general case uses [Theorem 2 of the fixed-group draft](fixed-group.md), so there is no claim of a uniform polynomial bound in the group order.

## 2. How fixing positive edges changes layered flow

For an arc $uv$ of cost $a$ use $(u,j)\to(v,j+a)$ in layers zero through $L$. Given $B\subseteq\{0,\ldots,L\}$, allow paths from layer-zero sources to sinks at levels in $B$. Flow is the maximum number of vertex-disjoint paths, counting endpoints. Different copies of one original vertex in different layers are distinct.

In the layered bipartite graph copy each mandatory row and column in every layer. Include optional rows only at level zero and optional columns only in levels in $B$. Edges advance by their costs. With $n$ mandatory pairs, flow equals maximum matching size minus $n(L+1)$. Disjoint paths give simultaneous augmentations from the layerwise base matching. Conversely, augmenting the base to maximum size preserves coverage of already matched vertices. Take the symmetric difference with the base. This works for multiple permitted sink levels.

Take a mandatory matching of cost $h$. Fix its $p$ positive edges, $p\le h$, and remove their rows and columns. Contract the remaining zero edges of that matching to form the residual digraph. The two layered flow values differ in absolute value by at most

$$p(L+1).\tag{1}$$

Indeed $p(L+1)$ mandatory rows and as many mandatory columns disappear. The maximum matching size can decrease by at most $2p(L+1)$ while the subtracted base size decreases by exactly $p(L+1)$. The two bases need not differ by short paths in the original graph.

## 3. An algorithm without knowing the attainable costs

Work in the current graph each round. If no cost-$d$ walk remains, stop. Otherwise make a local table storing one constructed mandatory matching per known cost, initially just the zero-cost base.

Choose the largest table value $h$ for which the current graph has a source-to-sink walk of cost $r=d-h$. At least $h=0$ qualifies. Fix the corresponding positive edges as in Section 2. Put

$$B=\{d-f:f>h,\ f\text{ is in the table}\}.$$

In the current graph no source-to-sink walk has cost in $B$. If $B$ is nonempty, use residual layers zero through $r-1$ and sink levels in $B$. By (1) the flow is at most $pr$. Project a minimum vertex cut back to at most $pr$ vertices $X$ in the residual graph. For empty $B$ take $X=\varnothing$.

**If the residual graph has a cost-$r$ walk avoiding $X$**, scan it in order and remove each newly closed simple cycle on the first repetition of a vertex. Discard zero-cost cycles. If there are no positive cycles, the remaining simple path has cost $r$. Combine it with the fixed positive edges and unused base edges for a cost-$d$ solution.

Otherwise use the **first** positive cycle, of cost $a$. Removing it from the walk at that moment leaves a cost-$(r-a)$ walk avoiding $X$. All previously removed cycles were free, so this is still a continuous walk of that cost. The cycle and fixed edges give a mandatory matching of cost $h+a$ in the current graph. This cost is absent from the table, since otherwise $r-a\in B$, contradicting the definition of $X$. Add the new matching and choose $h$ again. The table has grown even if the new cost cannot yet be paired with a current walk.

**Why the order matters.** Consider just the arcs of the walk $s,u,v,v,u,t$, of respective costs $0,2,1,0,0$. Erase the cost-one loop and then the cost-two two-cycle. The original walk has cost three but there is no cost-one source-to-sink walk. Using the second erased cycle to claim a direct reduction from three to one would fail.

**If no such residual walk exists**, every cost-$r$ layered path meets some copy of $X$. The flow is at most $pr(r+1)$. By (1) again, the current graph's cost-$r$ flow is at most

$$pr(r+1)+p(r+1)=p(r+1)^2\le(d-r)(r+1)^2.$$

It is positive, so $r<d$. Find the corresponding minimum layered cut in the current graph and permanently delete its projection to vertices of the **current graph**. This second projection matters, since residual vertices need not be the vertices of the original contraction. Removing an internal vertex removes a pair of original base vertices. Deleting an optional vertex does not affect the base. Clear the local table and start the next round.

Each permanent deletion step eliminates some walk cost $r<d$ forever. Summing gives at most $K(d)$ deletions, with at most $d+1$ table entries per round. For a successful extension, restore previously deleted internal pairs using the original base matching. For a returned cut, all copies in layers zero through $d$ give a layered vertex cut. This proves Theorem 1.

## 4. One rank bound for several coefficients

Let $P$ be the transfer matrix after eliminating the mandatory block and let $c$ be its mandatory determinant or, for general graphs, its Pfaffian. See [Section 4 of the layered note](layered.md). Here we use $c$ without normalization. Give every edge a distinct variable. For integers work through degree $d$ in $z$ over the rational function field of the zero-cost edge variables. A missing target gives

$$\sum_{h\in A} c_h P_{d-h}=0.\tag{2}$$

For finite groups replace $d-h$ by $g-h$ and take $A$ to be the entire set of mandatory matching totals. Multiply each arc variable by the corresponding group basis element. With internal adjacency matrix $B$, take mandatory block $I-B$ and choose signs on the remaining blocks so $P$ enumerates all source-to-sink walks. The expansion of $c=\det(I-B)$ is over collections of disjoint cycles. The inverse has a formal expansion in arc variables since the constant matrix is invertible. Equivalently evaluate separately under each complex character and invert the transform. The group coefficients are rational functions of the arc variables. The $c_h$ for distinct attainable values are nonzero polynomials with disjoint monomial supports. For integer weights the same holds with only the positive variables, by different weighted degrees.

**Differentiation lemma.** Let $c$ be a column of $a$ linearly independent polynomials over a field of characteristic zero. One can choose at most $a-1$ variables such that mixed partial derivatives using these variables alone, including order zero, span dimension $a$ over the rational function field.

Start with $c$. Until the span is full, some derivative of a selected vector in some variable must lie outside it. Otherwise the product rule makes the entire span closed under every partial derivative. Take a reduced echelon basis with an identity matrix in the pivot coordinates. Each derivative of a basis vector has all pivot coordinates zero and thus vanishes. In characteristic zero the basis vectors would all be constant, forcing a constant linear relation on the entries of $c$ if the span were proper. Each increase in dimension needs at most one new variable.

Apply these derivatives to (2). Except for the term where all derivatives hit $c_h$, every product-rule term differentiates $P$ at least once. The columns of all such terms lie in one small space. Write

$$M=\begin{pmatrix}A_0&C\\D&E\end{pmatrix},\qquad P=E-DA_0^{-1}C.$$

where $A_0$ denotes the whole mandatory block. One derivative gives

$$\partial P=\begin{pmatrix}-DA_0^{-1}&I\end{pmatrix}(\partial M)
\begin{pmatrix}-A_0^{-1}C\\I\end{pmatrix}.$$

For further derivatives, differentiating the left factor $[-DA_0^{-1},I]$ gives that same factor times the mandatory columns of $\partial M$, followed by $-A_0^{-1}$ and zero-column padding. Thus the leftmost vector is always one column of the original left factor indexed by a differentiated variable. The row argument is symmetric. One variable occupies one position in the bipartite matrix and at most two in the skew matrix.

For integer costs differentiate only in positive-cost variables. These carry at least one power of $z$, so per position only the $d$ coefficient columns of degrees zero to $d-1$ of the left factor are needed. By full rank in the differentiation lemma all columns of every $P_{d-h}$ belong to this common space. This proves Theorem 2. For a finite group each position costs at most $q=|\Gamma|$ coefficient columns, giving dimension at most $q(|A|-1)$ for the joint column space of the $P_{g-h}$.

## 5. From rank to a cut when all cycles have sum zero

Let arc labels lie in a finite abelian group $Q$ and assume **every directed cycle has label sum zero**. Let $P_g$ be the generating matrix for all source-to-sink walks of sum $g$, with independent arc variables. If its symbolic rank is $r$, then at most $|Q|r$ vertices hit every such walk. In a directed acyclic graph, $r$ suffice.

First change vertex potentials to zero all internal labels of each strongly connected component. Take a root per component and use the sum along a path from the root as the potential of its endpoint. Appending a common return path shows independence of path choice. Give sources and sinks potential zero. Add the tail potential minus the head potential to each arc label.

For state $(v,h)$ let $a(v,h)$ be the column generating walks from the sources to $v$ of label sum $h$. At a source only its sum-zero column is nonzero, equal to the corresponding unit vector. Start with all demands $(t,g)$ for $t\in T$. Process strongly connected components in reverse topological order, maintaining pending states and chosen cut vertices. Every originally demanded walk avoiding the chosen vertices must have a prefix reaching a pending state. Compute all columns in the original graph throughout.

Let the current state columns span $W$ of dimension $d'$. For the component $C$ in this step, let $T_h$ be the vertices demanded at label $h$. Defer sources. Write $W_0$ for the span of the pending columns outside $C$. For each entering arc $e=uv$ with $u\notin C,v\in C$ and label $b$, the predecessor column for state $h$ is $a(u,h-b)$.

Let $W'$ be spanned by $W_0$ and all these predecessor columns already in $W$, of dimension $d''$. This space has a basis independent of all arc variables entering $C$. Both predecessors and other pending demands lie in earlier components. Membership in $W$ is tested over a rational function field, but the selected columns themselves contain none of those variables.

**Cut for one label.** Quotient the label-$h$ demand columns of $C$ by $W'$ to get a matrix $R_h$ of rank at most $d'-d''$. Consider an entering arc $e=uv$ whose predecessor column is outside $W$. Let $L$ denote the quotient map, chosen independently of the entering variables, and $K$ the transfer matrix of all walks in $C$, including length zero. A prefix enters $C$ exactly once and all internal labels are zero. Thus

$$\partial_{x_e}R_h=L a(u,h-b)\, K[v,T_h].$$

The column factor on the right lies outside the column space of $R_h$. Differentiating $R_h y=0$ for a right null vector $y$ shows $(\partial R_h)y\in\operatorname{col}R_h$. Hence $K[v,T_h]y=0$. The row of every such $v$ belongs to the row space of $R_h$.

There cannot be more than $d'-d''$ vertex-disjoint paths from these bad entry vertices to $T_h$. Otherwise specialize just the arcs on the disjoint simple paths to one and the other arcs to zero, obtaining a larger permutation submatrix in $K$. The specialization is valid since the retained paths are disjoint and acyclic. Menger's theorem supplies a cut of size at most $d'-d''$ for this label.

Take the union over labels at cost at most $|Q|(d'-d'')$. Walks avoiding it must enter along arcs whose predecessor columns belong to $W'$. Replace the demands in $C$ by these predecessor states, retaining all other demands. The new rank is at most $d''$. Sources may all be processed last. Only zero states have a walk to a source, and their nonzero columns are distinct unit vectors. Deleting those sources costs at most the remaining rank. Summing the rank drops proves the bound.

**Improvement for acyclic graphs.** Every component is a singleton. Delete its vertex if removing its demands lowers the rank. Otherwise every demand column lies in $W_0$. Differentiate in the entering arc variables to see that all predecessor columns also lie in $W_0$. Thus all demands can move backwards for free. Total cost is at most $r$. This version works even with infinite label groups, using only states that occur.

## 6. The single-path result for finite groups

First assume the set of attainable internal cycle-collection sums $A=H$ is a subgroup. Write $q=|\Gamma|$. Project labels to $Q=\Gamma/H$, where each directed cycle has sum zero. The walk matrix for the target coset is

$$\sum_{h\in H}P_{g-h}.$$

Section 4 bounds its rank by $q(|H|-1)$. Section 5 gives at most

$$\frac{q}{|H|}\,q(|H|-1)\le q(q-1)$$

vertices hitting every walk in the target coset, including walks of sum $g$.

If $A$ is not a subgroup, let $K$ be the group generated by cycle labels. Only internal cycles matter. Arcs between strongly connected components are on no cycle. Adjust potentials within each component in $\Gamma/K$ as in Section 5 and lift them arbitrarily to $\Gamma$ so the labels of internal component arcs lie in $K$. We have $A\subsetneq K$. By [Theorem 2 of the fixed-group draft](fixed-group.md), deleting at most $b_K$ internal vertices makes the remaining cycles generate a proper subgroup. Deletion only restricts extensions, so the target stays missing. The group order at least halves each time. After at most $\lfloor\log_2 q\rfloor$ steps the preceding subgroup case applies. This uses the fixed-group theorem and cannot in turn be used to prove that structural input.

**Finding a cut.** Merge optional rows into one new row and optional columns into one new column, retaining the original endpoints and edge identities. The [fixed-group matching algorithm](fixed_group.py) decides feasibility and constructs a witness. On failure find a minimum vertex cut from $(S,0)$ to $(T,g)$ in the state graph $(v,h)$ and project it back. The existence proof bounds the state cut by $q$ times the guaranteed original size. For the exact constant in that proof, enumerate original vertex sets and test each in the state graph. The algorithm need not evaluate symbolic ranks.

## 7. Reproduction and limits

~~~bash
python3 -B -m unittest -v test_walks
python3 -B verify_walks.py
~~~

* The [integer interface](ascent.py) accepts the same input as the [earlier interface](layered.py). It returns original vertices directly, numbering internal vertices by the rows of the displayed base matching, then sources and sinks. Of 4,000 integer queries, 1,093 gave witnesses. Of the remaining 2,907, 324 were still feasible. A separate search checked all returned hitting sets.
* The [group interface](group_walk.py) represents group elements by coordinate tuples. Among 1,008 targets, 515 were impossible. Separate enumeration checked original paths, cycle collections and small hitting sets. Finite-field characters tested coefficient matrices. All 818 applicable rank and cut comparisons were consistent. Numerical evaluations only lower-bound symbolic rank.

The extension problem requires a source-to-sink path. In Chao Xu's original question a solution relative to a base matching may consist entirely of cycles. Cutting open a cycle and requiring the same endpoints to reconnect removes the freedom of choosing an optional row and column independently.
