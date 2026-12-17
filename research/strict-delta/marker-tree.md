# A constructive marker tree for the TU transfer

[Main proof, Section 2](tu-feasibility.md) · Technical appendix

The graph at the center has to see each three-element attachment as either a triangle of arcs or a star of three tension edges. Also, a binary decomposition must work for integer kernel vectors, including the signs on all real elements. This appendix details one way to meet both requirements. The construction uses Seymour's theorem and the star idea of [Aprile–Fiorini][AF]. It permits redundant interfaces, so the sizes and connectivity conditions of a *proper* matroid 3-sum are needed only at the initial splitting step.

## 1. Meaning of a tree

A piece is a regular binary column matroid. Its columns are either real elements or markers. The two ends of a tree edge carry matching copies of one nonloop or of a three-element circuit. Distinct incidences at a piece use disjoint columns. A binary assignment to the real elements is accepted if it extends to kernel vectors on the pieces with identical coefficients on matching markers. This relation can be composed in any order by existential elimination. In the triangle case the all-ones triple is locally a kernel vector. Thus equality modulo that triple at a joining edge is equivalent to equality, by changing one copy. We will also use the analogous signed integer relations in the main proof.

The construction for a connected regular input has the following properties.

* The accepted binary vectors are exactly the binary kernel of the input. Every real element occurs at one piece.
* Leaves and internal pieces alike are graphic, cographic with all participating three-element bonds stars, or of rank at most ten. The rank bound suffices even in the presence of parallel copies.
* The total number of columns over all pieces is polynomial. The construction uses polynomial time on a binary matrix. A centroid weighted by real elements has every branch of real weight at most half the input weight.

For disconnected input, first use the separate components. A lone loop or coloop is a constant-size case. Components, for example, are obtained from connected components of the bipartite support of a standard representation including isolated elements, since the fundamental circuits generate the binary cycle space.

## 2. Splits while preserving marked triangles

Begin with one node. At a nonsmall node simplify by retaining one representative of each parallel class. No loops arise in the connected nontrivial pieces being split. Simplification is used to find a separation, not to discard a variable. Graphic and cographic matroids are closed under restoring parallel copies, via duplication and series subdivision in the corresponding graphs. If rank is at most ten we may instead stop immediately.

Use polynomial graphic recognition and graph construction on the binary representation or its dual, for example [Bixby–Cunningham][BC]. If the simplification is neither graphic nor cographic and has rank above ten, use a 2-separation if possible. Otherwise it is 3-connected and by [Seymour, §14, in particular (14.3) and its proof][S] has an exact 3-separation with at least four elements per side. The exceptional ten-element matroid cannot arise at this rank. To find these separations minimize
$$
\lambda(X)=r(X)+r(E\setminus X)-r(E)
$$
on the simplified ground set. This is submodular with polynomial rank evaluation. Enumerate two prescribed elements per side for the first search, four per side for the second, requiring them to stay on their prescribed sides. Fixing these inclusions and exclusions preserves submodularity. Use [polynomial submodular minimization][SFM]. In the connected case the first search seeks value one. In the 3-connected case the second seeks value two.

Let $W$ be the intersection of the two binary spans. It has dimension one or two. Make a copy of every nonzero vector of $W$ on each side, with corresponding copies paired. These are the new single marker or triangle. Before any redistribution this is exactly the binary construction of [Seymour, §2, especially (2.9)][S]. For each side, its sum of selected vectors must be in $W$, and equality of these two sums is equivalent to admitting matching marker coordinates. The factors are regular by the minor statements in [Seymour, (2.6) and (4.1)][S], the latter used only on the 3-connected simplification. They are also connected. The new marker set is contained in one component, and any other component would be disconnected from the entire input to that split. Indeed its kernel choices would be independent of the marker and would give a direct summand. Restore all old parallel copies to the side of their representative.

An old marker triple may straddle this split. Move its lone member onto the side of its other two members. Its binary vector is the sum of the other two and lies in $W$. Thus it has a parallel copy in the new markers on **both** sides. Leave those new markers in place. Moving the old element duplicates a vector on one side and removes a duplicate on the other. The two simplifications are unchanged. The externally visible binary relation is unchanged, too. For a selected moved member, add its vector to the common interface sum on both sides, equivalently flip the matching new marker bit on both sides. This is reversible. Repeat separately for every split old triangle, attaching its old neighbor to the side now containing the whole triple. This also works at a 2-split. An old singleton attaches where its column is. This proof uses no assertion that a 3-separation chosen on an arbitrary nonsimple piece must yield regular factors.

For a size check, let $s$ count simple elements. A 2-split gives $s_1+s_2\le s+2$ with $s_i\le s-1$ and a 3-split gives $s_1+s_2\le s+6$ with $s_i\le s-1$. Only nodes with $s>10$ are split. The sum of $\max(1,s_i-6)$ for the two children is at most $s-6$ by the sum bound when both sizes are at least seven and the one-step decrease for the larger otherwise. The binary splitting process therefore has $O(N)$ nodes on $N$ real elements. Restoring copies and moving old markers add no new elements except the two copies of each new interface.

## 3. Making every cographic attachment a star

Here a triangle of the binary cographic matroid is a three-edge bond of the graph. Use a connected graph representation. The connected nonsmall piece has no loops or coloops in the matroid, so in particular the graph has no bridges. Let the marked bonds be disjoint as edge sets. They need not be disjoint as vertex sets. The following variant of [AF, Appendix C][AF] uses an explicit graphic connector, without needing its extra requirements on proper 3-sums.

**Uncross the bonds.** If two bonds give crossing bipartitions, all four corners are nonempty. No edge joins diagonally opposite corners since the bonds are edge-disjoint. Both shores of either bond induce connected subgraphs, so each bond is split one edge versus two by the other. The two single edges, one of each bond, are incident with a common corner in the sense of the four-part partition. That corner has a two-edge cut, necessarily minimal because the graph is bridgeless. Thus these two edges are parallel as cographic elements. Swap their marker names, an automorphism on binary vectors. The two new bonds isolate the two opposite corners adjacent to the common corner, as in [AF, Lemma 32][AF]. To see termination, use the sum over all marked cuts of the product of their shore sizes. Write the four corner sizes in a two-by-two array with the newly isolated corners on the diagonal, $a,b,c,d$ in row order. The reduction is $2bc>0$ by expansion. Other marked cuts are unchanged as they use none of the swapped edges. This is polynomially bounded for graphs without isolated vertices.

**Split a nonstar bond.** Suppose its oriented edges connect $u_j$ on shore A to $v_j$ on shore B, $j=1,2,3$. Make a cographic piece for each shore with a new vertex joined by three star edges to its three ends of the bond, allowing repeated ends. Equivalently, contract the opposite connected shore. No other marked triangle has edges on both sides. Indeed its bipartition is noncrossing, and none of its edges belongs to the splitting bond. Its two shores remain connected after contracting the opposite shore, which lies wholly on one of them. Incidences external to the cut thus stay together.

Make a third, graphic piece on three vertices with three parallel copies of a cyclic triangle. One triangle goes to each shore's new star. The third goes to the original neighbor at this bond. This replaces one node by a tree, with no real elements at the connector. The binary relation at the connector requires the three triples to add to a constant triple, since the incidence kernel of a single triangle consists of constant triples. To check equivalence write the old bond coordinates as $p_{u_j}+p_{v_j}$ over $\mathbb F_2$. The star triples have coordinates $p_{u_j}+a$ and $p_{v_j}+b$ for arbitrary star potentials $a,b$. They satisfy the connector condition. Conversely that condition determines the old triple up to adding a constant to all three coordinates. Shift all B-side potentials together to get the required exact triple without changing any internal tension. This proves binary equivalence, including in the presence of other attachments.

After a split the remaining old marked bonds are still noncrossing on each side. An existing star stays a star since a disjoint marked bond cannot use any of its three incident edges. The new bonds are stars. The number of nonstar bonds strictly decreases, hence there are at most linearly many such splits. The graph operations permit parallel edges. If the new piece is also graphic it may be represented graphically instead.

## 4. Why auxiliary interfaces need not be proper sums

For clarity, in lifting this tree to integer matrices one may **keep a column for every joined marker direction** until the end of the lifting proof. When combining two full-row-rank representations along the common space, retain one copy of the shared columns as auxiliary columns. They have no real variable and will be deleted. The full set including the retained columns continues to span the ambient pushout. A subset of columns that includes shared directions can assign them to either side for purposes of the rank calculation. Thus even if the nonmarkers in a piece fail to span the piece, the argument of Section 2.2 of the main proof applies to the enlarged matrix. At the end restrict to the real columns, removing redundant rows by rank. Keeping auxiliary columns during normalization is not the same as allowing arbitrary values on them.

For a bottom-up version retain all auxiliary columns in each branch until its normalization. Keep only its real and outward marker columns when giving the branch equations to the algorithm, with auxiliary coefficients set to zero. Deleting redundant rows leaves the same kernel over both the integers and the binary field. The rank-of-intersection argument of Section 2.2 holds for a subspace spanned by any subset of the other columns, regardless of whether that subset spans the whole piece. Thus a circuit crossing an interface still uses a marker direction even at these relaxed joins.

For a bounded-rank piece with many duplicates, take a binary column basis. There are at most $2^{10}$ distinct binary columns in normalized coordinates. A signing to a TU standard matrix exists by regularity, and can be found by finite exhaustive search on one representative of each type. Restore identical parallel copies and orient marker triples consistently. Their column signs can be set independently since triples are disjoint. For the center algorithm sum the contributions to the at most ten matrix rows and to the group by dynamic programming. An integer representative of any needed marker triple is bounded by $q-1$ in absolute value after fixing the last coordinate at zero. Thus all partial row sums have magnitude $O(q)$ times the number of incident columns, a polynomial state space in constant rank.

## Sources

* [P. D. Seymour, *Decomposition of regular matroids*, JCTB 28 (1980), 305–359][S].
* [M. Aprile and S. Fiorini, *Regular Matroids Have Polynomial Extension Complexity*, especially Lemma 7 and Appendices B–C][AF].
* [R. E. Bixby and W. H. Cunningham, *Converting Linear Programs to Network Problems*][BC].
* [S. Iwata, L. Fleischer and S. Fujishige, *A Combinatorial, Strongly Polynomial-Time Algorithm for Minimizing Submodular Functions*][SFM].

[S]: https://web.math.princeton.edu/~pds/papers/regular/paper.pdf
[AF]: https://arxiv.org/pdf/1909.08539
[BC]: https://doi.org/10.1287/moor.5.3.321
[SFM]: https://arxiv.org/abs/math/0004089
