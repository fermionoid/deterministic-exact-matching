# Testing an exact matching layer after cancellation

**Research draft for independent review.** This addresses [Chao Xu's Exact Matching question](https://chaoxu.prof/pages/open-problems.html). It gives sufficient conditions for a deterministic test and a reduction showing what remains open. Developed with Codex for @fermionoid. No priority claim is made.

[Scalar test](response.py) · [Finite checks](test_response.py) · [192-vertex witness](response-192.json) · [Lean lemmas](../Response.lean) · [Small alphabets](response-alphabet.md) · [Embedding the unrestricted problem](response-lift.md)

## 1. What is being tested

On an ordered loopless graph with $N=2h$ vertices and $m$ indexed edges put

$$
P(X)=\sum_{M}\epsilon(M)\prod_{e\in M} X_e ,
$$

where $M$ ranges over perfect matchings with exactly the prescribed red count $r$. The sign is the Pfaffian sign. A scalar evaluation is the target coefficient of the usual red-variable Pfaffian. Thus each nonzero value gives a witness, and $P$ is identically zero exactly when there is no solution. We fix a centre $a_e\in\{-1,1\}$, normally all ones, and expand

$$
P(a+zX)=\sum_{j=0}^h z^j H_j(X).
$$

A vanishing constant term means only that the signs cancel at the centre. A coefficient of a square-free monomial indexed by $S$ in $H_j$ is

$$
\sum_{M\supseteq S}\epsilon(M)\prod_{e\in M\setminus S} a_e,\qquad |S|=j .
$$

One could search over all $j$ prescribed edges. We test evaluations of the full polynomial instead. The order $j$ need not be small, or even known. The [previous construction](explicit.md) separated every primitive exchange and used a bound on their number. The following test has no such hypothesis. It also has no bound on the global quadratic sign rank or on the number of exceptional edges used.

**Theorem 1.** Fix an integer $b\ge0$. Suppose that on a feasible input at least one nonzero homogeneous part $H_j$ factors over the rationals as a product of any number of nonzero factors of the following types, up to a nonzero scalar.

1. Homogeneous polynomials of degree at most $b$.
2. Dense compressed determinants $\det(U^\top X_{I,J} V)$, where $I,J$ are disjoint lists of distinct vertices. The two matrices have full column rank $k$ and the middle matrix has one distinct physical variable for each row-column pair, possibly multiplied by an arbitrary fixed nonzero scalar. The order $k$ need not be bounded.
3. Dense compressed Pfaffians $\mathrm{Pf}(U^\top X_I U)$. Here $U$ has full column rank $2k$, the middle matrix is skew, and every unordered pair has a distinct physical variable in the upper triangle times a nonzero scalar.

There is a polynomial-time deterministic list of numerical Pfaffian tests that detects the input. The list uses only the vertex and edge indices, the centre and $b$. It requires no factorization, partition or prescription of $j$ edges. A single table of polynomial-bit integers also suffices. The list version uses polynomially bounded entries for fixed $b$. For a list fixed in advance on simple graphs, reserve positions for all unordered pairs and restrict each table to the input. The program instead numbers the actual input edges to reduce the exponent sizes. The case $b=0$ still allows both kinds of dense minors. A nonzero constant is an empty product.

This is a promise on feasible inputs. The theorem does not test whether the promise holds. On arbitrary graphs a nonzero test is decisive, but a failed list can be inconclusive. In particular the [cluster reduction](response-lift.md) places the full original problem inside a single response degree.

The use of shifted polynomials has broad precedents in polynomial identity testing. For background see [Forbes, Saptharishi and Shpilka on shifts and support concentration](https://arxiv.org/abs/1309.5668). Our criterion concerns the factorization of one homogeneous part, which may itself have large degree and exponentially many terms.

## 2. One system of exponent labels

Use positive vertex numbers $1,\ldots,N$ in this argument. Number physical edge positions $i=0,\ldots,m-1$. First choose a secondary code $c_i$ for each position. For $b=0$ take $c_i=0$. Otherwise put

$$
B=1+b\max(m,1)^b,\qquad
c_i=\sum_{l=1}^b i^l B^{l-1}.
$$

Among monomials of the same degree at most $b$, the total code determines the multiset of variables. There are no carries, and the first $b$ power sums and the cardinality determine a multiset of size at most $b$ over characteristic zero by Newton's identities. Put

$$
D=1+N\max_i c_i,\qquad
w_i=Duv+c_i
$$

on edge $i=uv$. Replace $X_i$ by $T^{w_i}$. All exponents are polynomial for fixed $b$. The code in [response.py](response.py) may use the number of incident vertices for $N$, which agrees on every feasible nonempty graph.

For the first type of factor, two monomials of equal degree cannot tie. The entire degree is at most $h$ because this is a factor of $H_j$. A unit gap in the first score dominates all secondary scores.

For the determinant type, expand on the choices of basis rows of $U$ and $V$ by Cauchy–Binet. For fixed bases, the unique maximum of the product-score sum pairs the two increasing lists in increasing order. An inversion can be improved strictly since for $a < b'$ and $c < d$ the gain is $(b'-a)(d-c)>0$.

Scan the rows of $U$ in decreasing vertex order and include a row whenever it increases the rank. The chosen basis contains as many elements above each threshold as possible, namely the rank of that suffix. Thus its sorted entries dominate coordinatewise those of every other basis. The same holds independently for $V$. Positive vertex numbers and strict monotonicity now give a unique pair of maximizing bases. The corresponding monomial has nonzero coefficient. In particular its term cannot disappear in the expansion.

For the Pfaffian type, use the alternating minor expansion

$$
\mathrm{Pf}(U^\top X_I U)=
\sum_{S\subseteq I,\ |S|=2k}\det(U_S)\mathrm{Pf}(X_S).
$$

This follows by taking exterior power $k$ of the alternating form and comparing the coefficient of the full volume form. For a fixed basis the unique maximum pairs the two largest entries, then the next two largest, and so on. Indeed for $a < b' < c < d$ the pairing $(a,b'),(c,d)$ strictly beats both alternatives. The same suffix-rank argument selects a unique maximizing basis.

Since the secondary code cannot upset a strict primary gap, each factor has a nonzero image under the same substitution. Products of nonzero univariate polynomials are nonzero. No assumption that the factors were supplied is made. In particular

$$
F(z,T)=P\big((a_i+zT^{w_i})_i\big)
$$

is nonzero. Its degree in $z$ is at most $h$, and its degree in $T$ is at most $L=h\max_i w_i$.

## 3. Numerical tables and certified witnesses

**Single integer evaluation.** Use the substitution $z=T^{L+1}$. Different degrees in $z$ give disjoint intervals of exponents, so the univariate polynomial remains nonzero. Its sum of absolute coefficients is at most $2^h m^h$ when $h>0$. Choose an integer $T$ larger than that bound. A signed integer polynomial with coefficients strictly smaller than the base in magnitude cannot evaluate to zero unless all coefficients vanish. Reduce modulo the base and divide successively. The resulting table has polynomial bit length. Trivial size checks handle empty graphs.

**Smaller entries.** The program tries primes $p$ larger than both $h+1$ and $L+2$. At least one among $1+h(1+\mathrm{bitlength}(\max(1,m)))$ distinct such primes preserves a given nonzero coefficient of $F$, by the preceding magnitude bound. The primes can be found in polynomial time by trial division in a polynomial range, using the standard bound for the prime of index $k$. At that prime, sample all $T=2,\ldots,L+2$ and $z=0,\ldots,h$. The grid contains a nonzero evaluation by the univariate root bound applied twice. A modular nonzero value is also nonzero over the integers.

The implementation interpolates in the red variable at $0,\ldots,h$ over that prime field. For each value it uses a pivoted skew Schur complement. To recover a matching keep the successful weights and prime fixed. Bisect the available edges incident to the first live vertex. The two restricted coefficients sum to the current nonzero coefficient, so a nonzero side survives. After one edge remains, delete its endpoints and subtract its red bit. Its signed weight is a unit. Continue and check the physical IDs against the original graph.

Each scalar test takes $O(N^4+mN)$ field operations with this interpolation implementation. Recovery uses at most $O(N\log(m+1))$ further tests. The full grid is polynomial for fixed $b$, often much too large for direct use. The default program tests a prefix and returns an explicit unknown on failure. The bound on distinct values in the separate [small-alphabet theorem](response-alphabet.md) concerns a different list.

## 4. An interacting family with a high first nonzero degree

Use integers $t\ge2$, even $s\ge2$ and $b\ge1$. Here $b$ denotes the size of a compressed determinant, and may grow. Put $q=s+b+1$. Make $t$ cells, each with $s$ terminals and $q$ internal vertices on each side. Put all left vertices first in the global order, then all right vertices. Within each shore use the same cell order and put terminals first in each cell.

* Join all $2st$ terminals by an arbitrary simple coloured graph, even allowing edges on the same side. Our main example uses a red clique.
* In each cell join the internal left and right vertices by a complete blue bipartite graph.
* Join left terminals to all internal right vertices of that cell. In row $j$ numbered from zero, positions $j$ and $j+1$ are red and all others are blue. Use the transposed pattern between internal left vertices and right terminals.

Take centre one and $h=t(s+q)$. For $0\le r\le 2st$ we claim that the first nonzero degree is exactly $bt$ and

$$
H_{bt}(X)=(-1)^{h(h-1)/2+st+r}\binom{2st}{r}
  \prod_{i=1}^t \det(W^\top X_i W). \tag{1}
$$

Here $X_i$ is the $q$ by $q$ internal variable matrix. The first $s+1$ rows of the $q$ by $b$ matrix $W$ are copies of the row $((-1)^j,\ldots,(-1)^j)$ in row $j=0,\ldots,s$. The last $b$ rows form $-I_b$.

**Lower degrees vanish.** In the expansion mark each edge that contributes its variable instead of its centre. In a cell with at least two unmarked internal-internal edges, interchange the right endpoints of the two such edges with smallest left endpoints. This preserves the marks and red count and reverses the sign. It is an involution. In the survivors at most $t$ internal-internal edges can be unmarked. If $l$ terminal-terminal edges are used, $2st-2l$ terminals are matched internally, leaving $bt+t+l$ internal-internal edges. Thus at least $bt+l$ marks are necessary. At degree $bt$ there are no terminal-terminal edges and all marks are internal-internal.

**First surviving terms.** It remains to compute the coefficient at one cell. Keep a red variable $y$, put $J$ for an all-ones rectangle and let $D$ be the $s$ by $q$ matrix with ones at $j,j+1$ in row $j$. The determinant has the block form

~~~math
\det\begin{pmatrix}
0 & J+(y-1)D\\
(J+(y-1)D)^\top & J+zX_i
\end{pmatrix}.
~~~

For the coefficient of $z^b$, exactly one internal-internal position supplies an unmarked one. The row and column outside the terminal block that supply this one can be collected by bordering the two terminal rectangles by an all-ones row and column. More explicitly let $R$ be $J+(y-1)D$ followed by one all-ones row. Replacing $J$ in the lower right block by a scalar $u$ times $J$, the coefficient of $u$ is the negative of the determinant with a further row and column, with zero corner and entries one just at the internal positions. This is the rank-one determinant identity. Move the new row and column beside the terminals. The two permutation signs cancel, and the desired coefficient is

~~~math
-[z^b]\det\begin{pmatrix}
0 & R\\
R^\top & zX_i
\end{pmatrix}.
~~~

Subtract the last row from the others in $R$ and extract $(y-1)^{2s}$ from the two copies. The resulting matrix of rows $R_0$ consists of $D$ followed by the all-ones row. Its first $s+1$ columns form a unimodular matrix. The adjacent-sum rows force an alternating vector and, since $s$ is even, its sum fixes the first entry with coefficient one. Also $R_0 W=0$. The change of columns consisting of the first $s+1$ coordinate vectors followed by $W$ has determinant $\pm1$. Apply it and its transpose to the internal coordinates. Expanding in the now forced first $s+1$ pairs gives
$(-1)^s(y-1)^{2s}\det(W^\top X_i W)$ after extracting $z^b$ and including the initial minus. Multiplication across cells and the row-before-column Pfaffian sign give (1). Each determinant is nonzero already on the submatrix of the last $b$ internal rows and columns, so the stated degree is attained.

All counts from 0 through $2st$ occur. Larger counts are impossible since every red edge meets a terminal. This makes the family useful for comparing proofs and tests rather than for claiming intrinsically hard instances.

**Why the usual parameters can grow.** With a red clique, use the target $st$. Fixing any perfect matching on the terminals leaves arbitrary internal permutations in every cell. Conversely every terminal permutation across the shores works. Thus changing the terminal diagonal matching by any single cycle of length $st$ gives $(st-1)!$ distinct primitive directions. Each reverses the sign since $st$ is even. Independent three-by-three subboards give the rank lower bound

$$
2\left(\lfloor st/3\rfloor+t\lfloor q/3\rfloor\right)
$$

on the entire target layer by the [six-permutation argument](trade-barrier.md#5-the-rank-lower-bound). This is a lower bound for that sign representation, not for arbitrary algorithms. All edges occur at this target. For an edge between a terminal and an internal vertex take a second edge in the opposite rectangle of the cell with the opposite colour, match the remaining terminals by the clique and finish each internal square. Deleting fewer than $2s$ vertices preserves connectivity. A cell with internal vertices left on both shores still reaches at least one of its $2s$ terminals. If one internal shore has been deleted, at least one terminal on the needed shore survives since $q+s>2s$. All remaining terminals form a clique. Deleting all $2s$ terminals of one cell disconnects it from the rest.

## 5. A failure at degree zero in the code

A [later family](order-trap.md) rules out extending the test without a structural hypothesis even with edge-index moments through order three. The smaller example below illustrates the issue without tie breakers.

Skipping the secondary code is unsafe outside the dense-minor criterion. Use one-based row labels $(30,10,5,15)$ and column labels $(1,2,3,4)$. Give each row the column in the same position and the next column cyclically. Pair all unused vertices consecutively, and colour every edge blue. The two perfect matchings have opposite signs. On the eight-cycle both use exactly the multiset of products $15,20,30,60$. Thus the two terms cancel for every choice of the two scalar parameters in the unrefined test. The polynomial itself is nonzero. In this case the first degree is linear and the secondary code breaks the equality. This example concerns one fixed ordering.

## 6. Reproduction and scope

The [Lean file](../Response.lean) verifies finite incidence identities for normalized coefficients, the absence of an isolated edge on a nonzero linear slice, separation of digit ranges, the signed integer digit test and the two strict inequalities in the greedy expansion. It does not verify the determinant identities, the graph constructions, polynomial-list complexity or the Python implementation.

Run the following with the standard library and assertions enabled in this directory. The reported runs used CPython 3.13.17 and Lean 4.37.0 on a CPU. These are internal checks.

~~~sh
python3 -B test_response.py centre
python3 -B test_response.py four 0 729
python3 -B test_response.py random 170617 192
python3 -B test_response.py collision
python3 -B test_response.py formula 1 2 1
python3 -B test_response.py formula 1 2 2
python3 -B test_response.py formula 1 2 3
python3 -B test_response.py formula 1 4 2
python3 -B test_response.py formula 2 2 2
python3 -B test_response.py formula 2 4 1
python3 -B test_response.py block 4 2 1
python3 -B test_response.py block 4 4 3
python3 -B test_response.py block 6 4 4
python3 -B test_response.py block 8 4 3
python3 -B test_response_lift.py certificate
~~~

* Enumeration of physical matchings on the 729 simple labelled four-vertex inputs and 192 seeded graphs of order 6 to 10 checked 11,489 coefficients in the shift variable modulo 1009 over 3,147 targets. The five-test prefix returned 1,282 checked witnesses, 39 immediate size rejections and 1,826 unknowns. No feasible input in these samples remained unknown. Of the feasible inputs, 156 had first degree one and three had first degree two. The other 1,123 had a nonzero constant.
* An initial test mistakenly used an unsigned vertex identity for signed centres. It failed already on an all-blue square with centre signs $(-1,-1,1,1)$. The linear coefficients are $(-1,1,-1,1)$. At one vertex their unweighted sum is $-2$, whereas weighting by the centre gives zero. The corrected check and the explicit regression case pass. This correction is in the test, not in the scalar evaluator.
* With two seeded substitutions in each of six parameter triples, 144 checks compared the predicted coefficient from (1) modulo 1009 with interpolation on the entire graph and checked all previous degrees. One hundred of those coefficients were nonzero. This count includes repeated targets.
* The four larger graphs below all gave zero on the all-ones test and a verified matching on the next test. The order column is the theoretical order from (1). The program used the dense-minor list, with the secondary code disabled.

| Vertices | Edges | Target | First degree | Recovered edges |
| ---: | ---: | ---: | ---: | ---: |
| 48 | 248 | 8 | 4 | 24 |
| 96 | 1,008 | 16 | 12 | 48 |
| 156 | 2,046 | 24 | 24 | 78 |
| 192 | 3,040 | 32 | 24 | 96 |

In the last example the full-layer sign rank is at least 52 and there are at least $31!$ sign-reversing primitive directions. The saved [physical edge witness](response-192.json) uses the indexing in [blocks](test_response.py). At $T=2$ the degree-24 coefficient from (1) is 2,776,254 modulo 3,232,517. The complete evaluation at $z=1$ is 942,056 in that field. Witness recovery took most of the roughly 286 seconds. The short certificate replay checks the actual pairs and colours directly.
