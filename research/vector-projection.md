# Exact Matching with fixed-dimensional integer values

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

## Theorem

On an undirected graph let the value of each perfect matching $M$ be

$$W(M)=c_0+\sum_{e\in M}c_e\in\mathbb Z^k.$$

The input vectors $c_0,c_e$ may be rational. Only the resulting matching values must be integral. Suppose every flip of one alternating cycle changes the value by a vector $v$ with $\|v\|_\infty\le D$. For fixed $k,D$ a deterministic polynomial-time algorithm decides whether a specified vector $b$ is attainable and constructs a matching if it is.

More precisely, there is an integer $L$ depending only on $k,D$ such that, with congruences interpreted coordinatewise,

$$F_b=\{W(M):W(M)\equiv b\pmod L\},\qquad P_b=\operatorname{conv}F_b,$$

we have

$$F_b=P_b\cap (b+L\mathbb Z^k).$$

We first recover all vertices of this convex hull with witnesses and then interpolate to the target. Intermediate points may leave the chosen residue class. The constants in this complexity bound are very large.

## 1. Uniform control of edge directions

Take any positive integer $L$. Put $S=\{v\in\mathbb Z^k:0<\|v\|_\infty\le D\}$ and $s=|S|$. Handle the absence of perfect matchings and the constant-value case directly. Assume $k,D\ge1$.

For an edge $[x,y]$ of $P_b$ choose matching witnesses of the endpoints. Their symmetric difference gives independently selectable gains summing to $y-x$. Ignore zero gains.

* If some $v$ occurs at least $L$ times, then $x+Lv$ and $y-Lv$ are in $F_b$. Their midpoint is the midpoint of the edge. Since an edge is a face, both points are on that edge, and $v$ is parallel to it.
* Otherwise $0<\|y-x\|_\infty\le s(L-1)D$. Each coordinate of $y-x$ is divisible by $L$, so the primitive integer direction has infinity norm at most $sD$.

For every $L$, the edge directions can therefore be taken from the same finite set

$$T=\{d\in\mathbb Z^k:0<\|d\|_\infty\le sD\}.$$

Extra directions do no harm. In the sequel each face is considered in its own affine hull.

## 2. Recovering all vertices

Enumerate realizable strict sign patterns for the dot products with all vectors in $T$. For each pattern choose one integer direction $h$. These are constantly many linear feasibility problems of fixed size. Require positive dot products to be at least 1 and negative ones at most $-1$, then clear denominators. Each vertex uniquely minimizes some such objective. Perturb a direction exposing the vertex to avoid all hyperplanes. Preserving the signs along the edges preserves optimality.

Fix $h$. First minimize $h\cdot W$ over **all** perfect matchings to get $A$. If $F_b$ is nonempty, let $Y$ minimize the objective within that class. Every nonzero cycle gain $v$ from $A$ to $Y$ satisfies $h\cdot v>0$, by independent flippability and the choice of direction. No gain occurs $L$ times, since reversing that many identical gains would improve $Y$ within the class. Hence

$$h\cdot (W(Y)-W(A))\le H=(L-1)\sum_{v\in S}|h\cdot v|.$$

Use [near-extremum search](bounded-change.md) to enumerate at most $2H$ required edges, minimizing $h\cdot W$ over completions each time. By the [optimal-face argument in ESA 2025, Theorem 9](https://arxiv.org/pdf/2506.22619#page=8), whenever $Y$ is not currently optimal we can require one or two more edges of $Y$ and strictly increase the minimum. Since values are integral, there are at most $H$ increases. Once $Y$ is optimal, every optimal completion has its value vector. Each cycle between tied optima has zero scalar gain and $h$ is nonorthogonal to every vector in $S$.

Keep the best congruent witness found for each $h$. These give exactly the vertices. If none is found the class is empty.

## 3. Integer interpolation on a line

Fix $d\in T$. Any multiset of vectors from $S$ summing to $td$ for a positive integer $t$ can be partitioned into groups with sums $jd$ where $0\le j\le B$, for a bound $B$ depending only on $k,D$.

Add $t$ marked copies of $-d$ and repeatedly extract a nonempty indecomposable zero-sum submultiset. Its number of marked copies gives $j$. Here is an explicit bound independent of $t$.

Let the columns of $A$ consist of $S$ and a separate column $-d$, kept distinct even if its value is repeated. Put $m=s+1$ and $C=k!(sD)^k$. In the cone $\{x\ge0:Ax=0\}$, each support-minimal nonzero ray has a primitive integer generator with entries at most $C$. On its support the kernel is one-dimensional, since otherwise moving along another kernel vector to the boundary would shrink the support. Choose independent rows and use cofactors for the bound.

Every real nonnegative kernel vector is a nonnegative combination of at most $m$ such generators. Repeatedly choose a ray inside the current support and subtract as much as possible, clearing at least one coordinate each time. An indecomposable nonnegative integer kernel vector is either a generator or has all these coefficients below 1. Otherwise we could subtract an integer generator. Hence $B=mC$ suffices.

Define

$$P=\operatorname{lcm}(1,\ldots,B),\qquad M_0=BP.$$

Suppose two matchings have values $x-\alpha d$ and $x+\beta d$ with $\alpha,\beta$ positive multiples of $M_0$. Then $x$ is attainable. Group the gains of their symmetric difference as above and discard zero-sum groups. We obtain integers from $1,\ldots,B$ totaling $\alpha+\beta$. Whenever the remaining sum exceeds $\sum_{j=1}^B(P-j)$, some $j$ occurs at least $P/j$ times, giving a batch of sum $P$. Since $\beta\ge BP$, repeat until the selected groups total exactly $\alpha$. Flipping their cycles realizes $x$.

The implementation need not form the zero-sum groups. Use $k$-dimensional subset-sum dynamic programming on at most $|V|/2$ cycles. Every partial sum has coordinate magnitudes at most $D|V|/2$. Save predecessors for recovery.

## 4. Choosing the modulus and interpolating from vertices

The direction space of a positive-dimensional face $F$ is spanned by a subset of $T$. So is the direction space of each relative facet $G$ of $F$. For every possible nested pair $U_G\subsetneq U_F$ differing in dimension by one, choose an integer normal $h$ perpendicular to $U_G$ but not to all of $U_F$. We need only $T$ to make these choices. Let $K$ be the least common multiple of all nonzero absolute dot products of these normals with $d\in T$, taking 1 for an empty list. Set

$$L=M_0 K^k.$$

Suppose $b\in P_b$. Start at $x=b$ and maintain $x-b\in(L/K^i)\mathbb Z^k$ at recursion depth $i$. Let $F$ be the smallest face containing $x$. A vertex already has a witness. Otherwise $x$ is in the relative interior. Take an integer direction $d\in T$ of an edge of $F$. The line through $x$ in this direction intersects $F$ in a nondegenerate segment $[x-\alpha d,x+\beta d]$.

Both endpoints lie on lower-dimensional faces. At the positive endpoint choose a relative facet $G$ containing it and a vertex $z$ of $G$. Its chosen normal $h$ gives

$$\beta=\frac{h\cdot(z-x)}{h\cdot d}.$$

The denominator is nonzero because the line reaches $G$ from the relative interior. All vertices are congruent to $b$ modulo $L$, so the numerator is divisible by $L/K^i$. The absolute denominator divides $K$. Thus $\beta$ is a positive multiple of $L/K^{i+1}$, as is $\alpha$. Both endpoints satisfy the next invariant.

Depth is at most $k$, so both lengths are always positive multiples of $M_0$. Recursively obtain the two witnesses, then use Section 3 for the current point. The tree has at most $2^{k+1}-1$ nodes. Starting at any $b'\in P_b\cap(b+L\mathbb Z^k)$ proves the stated equality.

All convex hull computations have fixed dimension and a bounded number of vertices. Rational operations require polynomial bit length. For fixed $k,D$ the search depth is constant, but the polynomial degree can depend on $k,D$.
