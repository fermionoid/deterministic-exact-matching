# Exact Matching in the affine hull of red endpoint counts

> **Research draft · Awaiting independent review**
>
> This is a follow-up to [@NickGuAI’s proposal in PR #1](https://github.com/fermionoid/deterministic-exact-matching/pull/1) on [Problem 1 from Chao Xu](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time question remains open.

[PDF with diagrams](output/pdf/profiles.pdf) · [TeX](profiles.tex) · [Matching algorithm](profiles.py) · [Integer search](integer_sections.py) · [Enumeration checks](verify_profiles.py) · [Tests](test_profiles.py)

**Main idea.** Before searching for a perfect matching with $k$ red edges, find every linear equation shared by the counts of red endpoints in all perfect matchings. On the 96-vertex graph below, this reduces seven free counts to zero once the target is fixed. [Section 8](#8-two-checks-on-the-proposal-and-one-limitation) addresses the two proof questions raised in the PR.

**Credit and scope.** [@NickGuAI](https://github.com/NickGuAI) proposed counting complete red blocks or endpoint types, eliminating variables using component balances and treating matching deficiency separately for each parity pattern. See the [proposal at revision 8d959bf](https://github.com/NickGuAI/deterministic-exact-matching/blob/8d959bfed8ed1531edefcb7fa4448e12737ad4f9/research/counts/theory.md), the [deficiency identity](https://github.com/NickGuAI/deterministic-exact-matching/blob/8d959bfed8ed1531edefcb7fa4448e12737ad4f9/research/counts/deficiency.md) and the [original contribution record](https://github.com/NickGuAI/deterministic-exact-matching/blob/8d959bfed8ed1531edefcb7fa4448e12737ad4f9/reviews/EM-04/NickGuAI.md). This draft was developed with AI assistance after reading the proposal. It adds the full affine-hull computation, allows adjacent classes and clique classes, and uses separating inequalities at integer points. The implementation is separate. The experiments below are internal checks.

## 1. A ring with redundant counts

Take $t\ge3$ layers in a ring. The left side $L_i$ of layer $i$ consists of $s$ disjoint triangles. Its right side $R_i$ consists of $s$ isolated vertices. Color the triangle edges blue. Add all blue edges between $L_i$ and $R_i$ and all red edges between $R_i$ and $L_{i+1}$, with indices modulo $t$. There are no other edges. The graph has $4st$ vertices. After deleting fewer than $s$ vertices, both sides of every layer remain nonempty, so the complete joins keep the graph connected.

Write $x_i$ for the number of chosen red edges leaving $R_i$. Each triangle must send at least one edge outside. There are exactly $st$ triangles and $st$ right-side vertices to receive these edges. Hence every triangle sends exactly one. Layer $i$ receives $x_{i-1}$ red edges from the preceding layer and $s-x_i$ blue edges from its own right side. Thus

$$x_{i-1}+s-x_i=s,\qquad x_0=\cdots=x_{t-1}.$$

Every common value from $0$ to $s$ occurs. In each layer choose that many triangles to connect to the preceding layer, connect the rest locally and match the two remaining vertices in each triangle. Every edge occurs in some perfect matching.

Every component in the auxiliary block-count graph contains a blue triangle, so the bipartite component balances give no equations. The target leaves $t-1$ dimensions. The full affine hull has dimension one before imposing the target and zero afterwards. At $t=8,s=3$ the graph has 96 vertices, eight red blocks and precisely the counts $0,8,16,24$. Both vertex connectivity and the dimension gap can grow without bound.

## 2. The parameter and the claim

The input is an undirected red and blue multigraph on $n$ vertices, nonempty sets $S_1,\ldots,S_p$ that may overlap, and a type graph $J$ that may have loops. For distinct original vertices $u,v$, a red edge must exist exactly when there are types $i,j$ with $u\in S_i$, $v\in S_j$ and $ij\in E(J)$. A loop at $i$ specifies a red clique on $S_i$. The representation is directly checkable. Blue edges are unrestricted, even on a pair joined by a red edge.

Without supplied types one can group vertices whose red neighborhoods agree outside the pair. Such a transposition is an automorphism of the red graph. Composing transpositions gives transitivity. Each class is a clique or an independent set, and every two classes are completely joined or anticomplete. Vertices of red degree zero can be omitted from the types. This grouping uses only the red graph. Compare [neighborhood diversity of the underlying graph](https://arxiv.org/pdf/2510.12552#page=5).

For each perfect matching, assign the endpoints of every red edge to a compatible pair of types. Let $y_i$ count the endpoints assigned to type $i$. Include every possible assignment in the set $\mathcal Y$ of count vectors, **without imposing the target**. For the requested red count $k$ put

$$P=\operatorname{aff}_{\mathbb Q}\mathcal Y,\qquad
P_k=P\cap\{y:\textstyle\sum_i y_i=2k\},\qquad d=\dim P_k.$$

Reject if there is no perfect matching or the slice is empty. Membership in this affine space alone does not imply feasibility.

**Theorem.** For an explicit type representation, we can compute $P$, form the target slice and, when it is nonempty, decide feasibility and recover a witness in deterministic time $f(d)\operatorname{poly}(N)$. Here $N$ includes the graph and the type representation. The polynomial degree is independent of $d$. Even if one component contains many varying types, we need not enumerate its sign patterns.

If the types are the distinct shores of a fixed cover by complete red blocks and the edges of $J$ encode the blocks, all vectors satisfy the corresponding rational endpoint balance equations of PR #1. For that same cover, $d$ is at most the nullity after imposing those equations and the target. Different covers can give different parameters.

## 3. Recovering the affine hull

For an integer vector $a$, maximize $a\cdot y$ by an ordinary maximum-weight perfect matching. Score blue edges zero and each red edge by the largest compatible $a_i+a_j$, keeping an assignment that attains it. Keep the best-scoring parallel choice on each pair. Maximize cardinality first to allow negative scores.

Start from the vector $y^0$ of any perfect matching. Maintain the span $V$ of the differences between discovered vectors and $y^0$. Clear denominators in a rational basis of $V^\perp$. Minimize and maximize in each basis direction $a$. An extreme value different from $a\cdot y^0$ gives a point outside $y^0+V$. Enlarge $V$ and restart. If no direction succeeds, all count vectors are in the current affine space. There are at most $p$ enlargements and $O((p+1)^2)$ matching calls.

A nonempty target slice has codimension at most one in $P$. Choose $d$ actual coordinates $z$ that parametrize $P_k$. Use their rows and, when needed, the target equation to solve for the coefficients of the original independent differences. This yields

$$y=c+Bz,\qquad 0\le z_j\le n.$$

Coordinates of the differences have magnitude at most $n$, and their coordinate sums have magnitude at most $n$ as well. By Cramer's rule, all denominators divide a common nonzero determinant of absolute value $D\le (d+1)!(2n+1)^{d+1}$. We still need to check integrality and realizability.

## 4. Two matching tests for fixed counts

Take an integer vector with $0\le y_i\le |S_i|$ and $\sum_i y_i=2k$.

1. **Blue graph.** Retain all original vertices and blue edges. Add $y_i$ new vertices of type $i$, each adjacent exactly to $S_i$. All the new vertices together form an independent set.
2. **Red graph.** Take a second copy of the new vertices alone. A class is a clique exactly when it has a loop in $J$. Join two distinct classes completely when adjacent in $J$.

Both graphs have perfect matchings exactly when $y$ is realizable. For the forward construction from an original matching, number the assigned red endpoints within each type. In the blue graph match these vertices to their numbered copies and retain the original blue edges. In the red graph pair the copies according to the red edges. Conversely, replace each matched pair of copies in the red graph by the two originals matched to them in the blue graph. They are distinct, and the type representation guarantees a red edge. The graphs have at most $2n$ and $n$ vertices, respectively. In the ring example each block gives a complete bipartite component in the red graph, with count $x_i$ on both shores.

## 5. Separating inequalities at fixed parity

Both graphs consist of a fixed base plus classes of copies. A class is a clique or independent, has fixed neighbors in the base and is completely joined or anticomplete to every other class. For the resulting graph $H(y)$ write

$$D(y)=|V(H(y))|-2\nu(H(y)),$$

where $\nu$ denotes maximum matching size.

**Lemma.** For a nonnegative integer vector $y$, polynomially many ordinary maximum matching calls suffice to find $a\in\{-1,0,1\}^p$ such that every nonnegative integer $y'$ with the same coordinate parities satisfies

$$D(y')\ge D(y)+a\cdot(y'-y).\tag{1}$$

If $D(y)=0$, take $a=0$. Otherwise use a [Tutte–Berge maximizing set](https://math.mit.edu/~goemans/18438F09/lec3.pdf#page=2) $U$ with $D(y)=o(H(y)-U)-|U|$, where $o$ counts odd components. Specifically, let $E$ consist of vertices whose deletion leaves the maximum matching size unchanged and take the Gallai–Edmonds set $U=N(E)\setminus E$. Permutations within a class are automorphisms. Each class is deleted or retained in full, so testing one representative of each nonempty class suffices.

* Set $a_i=-1$ for an empty or entirely deleted class.
* Set $a_i=1$ for a retained nonempty independent class of isolated vertices in the remaining graph. A looped type does not qualify even when it currently consists of one isolated vertex.
* Set $a_i=0$ otherwise.

In the new graph delete the same base vertices and all negative classes. The deletion cost changes by $\sum_{a_i=-1}(y'_i-y_i)$. Positive classes remain isolated and contribute a change of $\sum_{a_i=1}(y'_i-y_i)$.

Each old zero class lies in one component. This holds for cliques, and an independent zero class has a shared surviving neighbor. Remove the classes that disappear, then resize the survivors. Distinct old components cannot merge, since every new adjacency corresponds to an old one. The total size within each old component changes by an even number. It may split, but an old odd component leaves at least one odd piece. An old even component cannot lose any odd contribution. The Tutte–Berge lower bound in the new graph gives (1).

Consequently positive deficiency on either side separates an infeasible trial point by the necessary inequality $a\cdot y'\le a\cdot y-D(y)$. Use that inequality only in its own parity class.

## 6. Integrality and parity

Multiply $y=c+Bz$ by the common denominator $D$. Integrality becomes a set of linear congruences in $z\in\mathbb Z^d$ modulo $D$. Intersect them one at a time, maintaining $z=z_0+Tw$ with $T$ a full-rank integer matrix, initially the identity.

Reduce the next congruence to $b\cdot w\equiv h\pmod D$ with coefficients reduced modulo $D$. Check a zero row directly. Otherwise extended Euclid gives a unimodular matrix $U$ with $bU=(g,0,\ldots,0)$. Setting $w=Uv$ leaves just $v_1$ constrained. Reject if $\gcd(g,D)$ does not divide $h$. Otherwise $v_1$ lies in one residue class of step $D/\gcd(g,D)$. Substitute to update the shift and the basis. This gives $y=b_0+Mw$, with integer $w$ in bijection with the integral points of the slice.

As long as the intersection is nonempty, the direction lattice contains $D\mathbb Z^d$, so its index is at most $D^d$. Each proper change at least doubles the index. There are at most $d\log_2D$ such changes. With coefficients reduced modulo $D$, each Euclidean transformation uses $O_d(\log(D+1))$ bits per entry. Products require $O_d(\log^2(N+2))$ bits. All dimension-dependent constants here are computable.

Branch on $w=2u+\tau$ for $\tau\in\{0,1\}^d$. This fixes the parity of every $y_i$. The bounds on the $d$ chosen coordinates give an initial bounded parallelepiped in $u$-space. Query only **integer points**.

1. For an out-of-range $y_i$, return the violated bound.
2. If either graph lacks a perfect matching, return the inequality from Section 5.
3. Otherwise reconstruct the original matching and stop.

Every returned inequality strictly separates the trial point and preserves all solutions in that branch. Its integer coefficients use $O_d(\log^2(N+2))$ bits. No fractional class sizes need a graph interpretation.

## 7. Fixed-parameter search with integer queries

The [integer search](integer_sections.py) uses the simplex and lattice-reduction ideas in [Sections 1–3 of Lenstra's paper](https://people.csail.mit.edu/rrw/presentations/Lenstra81.pdf#page=3). It stores just the half-spaces received so far.

At dimension $h\le d$, maintain a bounded rational polytope $K$ containing the candidates in the branch. In dimension zero test the unique possible point. In dimension one query the midpoint of the integer interval, rounding to an integer. An unsuccessful query cuts off at least half the interval. Assume $h\ge2$ below.

### 7.1 A large simplex

For $m$ current inequalities, intersect each set of $h$ linearly independent bounding equations and retain the feasible intersections. This gives all vertices. A nonempty bounded polytope has a vertex. If its dimension is less than $h$, some current constraint with nonzero normal holds at equality on every vertex. Otherwise the vertex average would satisfy every nontrivial constraint strictly. Reduce dimension as in Section 7.3.

Start with a simplex $S$ on $h+1$ affinely independent vertices. If a vertex of $K$ has a barycentric coordinate of absolute value greater than 2 relative to $S$, replace the corresponding vertex of $S$. Multilinearity of the determinant more than doubles the volume. At termination all barycentric coordinates throughout $K$ are in $[-2,2]$.

Let $v_0$ be a simplex vertex, $V$ the matrix of edge columns from it and $c$ the centroid. Under $x\mapsto V^{-1}(x-v_0)$ the simplex becomes standard and $K$ lies in $[-2,2]^h$.

### 7.2 A central integer point or a narrow direction

Apply Lenstra–Lenstra–Lovász (LLL) basis reduction with parameter $3/4$ to $V^{-1}\mathbb Z^h$. The Gram–Schmidt vectors $b_i^*$ satisfy $\|b_{i+1}^*\|^2\ge\|b_i^*\|^2/2$. Nearest-plane rounding of $V^{-1}c$ from the last vector backwards gives $V^{-1}z$ for $z\in\mathbb Z^h$ with

$$\|V^{-1}(z-c)\|_2\le \tfrac12\sqrt{\sum_i\|b_i^*\|^2}.$$

**Central point.** If every barycentric coordinate of $z$ is at least $1/(2(h+1))$, query $z$ and add the returned cut on failure. In the transformed coordinates the standard simplex contains the ball of radius $1/(2(h+1)\sqrt h)$ about the transformed point. The cut removes at least half the ball. The bounding box therefore gives a positive lower bound, depending only on $h$, on the fraction of volume removed.

**Narrow direction.** If the centrality test fails, some $\|b_i^*\|>1/(2h(h+1))$. Otherwise each rounding error coordinate and their sum would have magnitude at most $1/(4(h+1))$. The last orthogonal vector therefore also has a positive lower bound depending only on $h$. The vector $u=b_h^*/\|b_h^*\|^2$ pairs to zero with the preceding basis vectors and to one with the last. Thus $w=V^{-\mathsf T}u$ is a nonzero integer vector. The width of $w\cdot x$ on $K$ is at most $4\sqrt h\|u\|$, a function of $h$ alone. Enumerate the integers between its minimum and maximum and reduce dimension for each.

### 7.3 Dimension reduction and bit complexity

For $w\cdot x=r$, transform the row to $(g,0,\ldots,0)$ by a unimodular change of basis as in Section 6. Skip branches with $g\nmid r$. Fix the first new coordinate to $r/g$ and apply the same affine substitution to all current and future cuts. This gives an integer problem of dimension $h-1$.

Why does vertex enumeration preserve the parameter bound? Let $B$ bound the bit length of constraints at the current level, including later cuts.

* Cramer's rule gives $O_h(B)$ bits per vertex coordinate. Every positive-volume vertex simplex has volume between $2^{-O_h(B)}$ and $2^{O_h(B)}$. The whole polytope has volume at most $2^{O_h(B)}$. Each simplex search makes at most $O_h(B)$ replacements, and a recursion node adds at most $O_h(B)$ central cuts before termination or dimension reduction.
* Child constraints still need $O_h(B)$ bits. The simplex edge matrix and its inverse have entries of that size. The bound on $\|u\|$ gives the same bit bound for $w$ and the section value $r$. At most $h$ two-variable Euclidean transformations give substitution coefficients of $O_h(B)$ bits. New cuts come from substituting into the original count bounds or (1). For LLL, clear a common denominator and use its usual polynomial bit bound.
* Depth is at most $d$, with branching bounded in terms of $d$. Along a branch both the bit length and the number of stored constraints are $O_d(\log^2(N+2))$. Each vertex search thus considers at most $O_d(\log^{2d}(N+2))$ candidates. For $x\ge1$ and $a>0$, $(\log x)^a\le(a/e)^a x$. The logarithmic power fits in $f(d)\operatorname{poly}(N)$. Each integer query uses polynomially many matching calls.

The implementation uses exact Python integers and fractions for lattice and vertex operations, and NetworkX for matching. The cost can be high in large dimensions.

## 8. Two checks on the proposal and one limitation

**Zero copies.** In the lower bound of the [model-clique argument](https://github.com/NickGuAI/deterministic-exact-matching/blob/8d959bfed8ed1531edefcb7fa4448e12737ad4f9/research/counts/deficiency.md), replacing an even clique with zero copies can split an old component. The total order of its pieces has unchanged parity, so an odd component leaves at least one odd piece. This works when several even classes disappear at once. An even clique without a surviving neighbor was itself an even component. For the upper bound give an empty class a negative sign, which avoids relying on any adjacency of an absent copy.

**Local port count.** In the component-balance model, let $m$ count varying coordinates, $c$ count bipartite components containing varying ports and $d_0$ be the dimension after elimination. Restricting to varying columns preserves nullity. The rank is at most $c+1$, so $m-d_0\le c+1$. Every counted bipartite component has at least two occurrences of varying ports, since a lone occurrence would be fixed by that equation. There are $2m$ occurrences in all. After charging two to each of the $c$ components, at most $2m-2c\le2d_0+2$ remain. All residual counts are nonnegative, so a single component has at most $2d_0+4$ occurrences. Count components before removing ports fixed at zero and count both occurrences of the same coordinate within a component. The separation argument in Sections 5–7 does not rely on this local bound.

**Limitation.** In a complete graph on $2b$ vertices, color a fixed perfect matching red and all other edges blue. For $b\ge3$ the default red types are $b$ two-vertex cliques. An all-blue matching and a matching with any single prescribed red edge are feasible. Hence the affine dimension is $b$, leaving $b-1$ dimensions after imposing the target. This easy instance shows why the parameter need not be small. A uniform polynomial bound for general graphs remains open.

## 9. Reproduction

Run in this directory with Python 3.10 or newer and NetworkX 3.x.

~~~sh
python3 -B profiles.py
python3 -B -m unittest test_profiles
python3 -B verify_profiles.py --extended
~~~

Witnesses use original edge indices.

~~~python
from profiles import Profiles, thick_ring

n, edges = thick_ring(8, 3)
solver = Profiles(n, edges)
print(solver.find(4).yes)
print(solver.find(8).witness)
~~~

The optional `limit` caps the dimension. If the cap is exceeded, `yes` is `None` and the instance is undecided. The default has no cap.

| Check | Coverage | Outcome |
| --- | --- | --- |
| Four vertices, each pair absent, blue, red or both | 4,096 graphs, 12,288 targets | All agreed with direct pairing enumeration. All 8,103 positive witnesses checked against original edges. |
| Overlapping types, cliques and parallel edges | 2,400 inputs, 13,100 queries | 7,323 positive witnesses. Maximum observed slice dimension 3, with no dimension cap. |
| Two base vertices and two types | 256 templates, each copy count from 0 to 4 | 6,400 deficiencies and 43,264 same-parity inequalities checked. In 17,664 cases the new vector contained a zero. |
| Integer search and ring | 1,200 low-dimensional searches and 159 ring queries | Compared with enumeration. |
| Section 8 with $b=5,6$ | 13 targets in dimensions 4 and 5 | All 11 witnesses checked. Both negative answers agreed with enumeration. |

These checks cover the implementation in this draft. They do not verify the code submitted with the original proposal.
