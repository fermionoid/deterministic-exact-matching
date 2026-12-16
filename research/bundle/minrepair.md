# How many edge entries must change to recover a nonzero value?

**Research draft for independent review.** This note uses standard Pfaffian identities and weighted matroid intersection to investigate the [zero tests](order-trap.md) for [Chao Xu's Exact Matching problem](https://chaoxu.prof/pages/open-problems.html). The minimum edit result below concerns one numerical matrix. The [full-rank construction](fullrank.md) shows why the requested coefficient requires a separate argument. Developed with Codex for @fermionoid.

[All cofactors](cofactor.py) · [Cofactor tests](test_cofactor.py) · [Joint edits](minrepair.py) · [Minimum edit tests](test_minrepair.py)

## 1. All single-edge changes at once

Let $P_r$ be the coefficient of $Y^r$ in the red-variable Pfaffian, with one multiplier per physical edge. At fixed values $w$, changing only multiplier $e$ by $s$ gives exactly

$$
P_r(w+s\mathbf e_e)=P_r(w)+s\partial_e P_r(w).
$$

This follows from individual degree one. If $P_r(w)=0$, one edit succeeds exactly when some partial is nonzero. In that case adding one suffices. Any such partial is the signed target coefficient on the complementary vertices, with the red bit of the edge deducted. Thus a witness can be recovered there by the usual first-vertex expansion.

For a numerical alternating matrix $A$ of order $N$, let $C$ be the skew matrix of partial derivatives of its Pfaffian with respect to the upper entries. The identity $C=-\mathrm{Pf}(A) A^{-1}$ when $A$ is invertible is inconvenient at exactly the test points that cancel. Here is a direct cubic-time calculation that also handles singular matrices.

Move a nonzero pivot pair to the front, recording the permutation sign. Write $p=A_{12}$, and $u,v$ for the two remaining row vectors. Eliminate the pair to form

$$
S=A_{\mathrm{rest}}+(v^\top u-u^\top v)/p .
$$

If the remaining value is $f$ and the remaining derivative matrix is $G$, the current value is $pf$. Differentiating the Schur formula gives

$$
C_{1,\mathrm{rest}}=vG,\qquad
C_{2,\mathrm{rest}}=-uG,\qquad
C_{12}=f-(vG)u^\top/p,\qquad
C_{\mathrm{rest}}=pG.
$$

At an empty remainder use value one. A zero matrix of size two has value zero and upper derivative one. At a zero matrix of order at least four both the value and all first derivatives are zero by homogeneity. Undo permutations with their signs. This proves the recurrence without dividing by the final Pfaffian.

Interpolate at $N/2+1$ distinct points in a prime field of odd characteristic greater than $N/2$. For edge $ij$ multiply $C_{ij}$ by $Y^{b_e}$, where this exponent is the red bit. The code uses the bit directly, including for physical edges currently assigned zero. A smaller degree bound is valid only if justified combinatorially for all matchings. The full calculation costs $O(N^4+mN^2)$ field operations on $m$ physical edges, including interpolation for all targets and entries. Modular zeros only certify failure in that field and at that centre.

## 2. Minimum simultaneous edits at a numerical point

Take a square matrix $B$ of order $n$ over a field and a set of allowed positions. In the bipartite calculation $B$ is obtained by fixing the red variable to one, so a multiplier increment of one is a matrix increment of one. There is a deterministic polynomial-time algorithm to find a smallest set of allowed positions whose simultaneous increment by one makes the matrix nonsingular, or to decide that no such change is possible. Allowing arbitrary new values cannot decrease the optimum.

For each column $j$, create a group containing its original column vector of cost zero and one standard basis vector $e_i$ of cost one per editable position $ij$. Distinct copies are different ground elements. Seek an independent transversal with minimum cost. This is a linear matroid intersected with the partition matroid of column groups. We use the [weighted matroid intersection algorithm in Schrijver, §41.3](https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/Schrijver-41%3AMatIntersection.pdf#page=8).

**Why column replacement gives the minimum number of edits.** Give each allowed position an independent formal increment. Expanding the determinant by columns, each monomial in the increments has as its coefficient the determinant of exactly the corresponding transversal. It is nonzero precisely when the chosen column vectors are independent. Any successful perturbation therefore contains a nonzero transversal monomial in its set of edited positions. Conversely let $S$ be the positions of a minimum-cost independent transversal. No proper subset contributes a nonzero coefficient. Setting exactly the variables in $S$ to one evaluates to the one nonzero coefficient, over any field. This proves both assertions.

**Implementation.** Start with a maximal independent set of cost-zero columns, optimal at its cardinality. In the exchange graph a free column can start an augmenting path. Choosing a vector for the current column either ends the path by increasing the linear rank or displaces a previously used column that can be exchanged for it. The arc cost is the added cost less the displaced cost. Gaussian elimination finds all these possibilities, including every displacement when the added vector lies outside the current span. Use minimum cost followed by minimum length. The program suppresses moves back to a free group. A path containing one can start at that free group instead, because the removed prefix can be closed back to its own free starting group and no negative cycle exists at an optimum. A self-loop likewise cannot improve a shortest path. Repeating the weighted augmentation gives the required transversal. The final numerical determinant is checked independently by row reduction.

The method optimizes ordinary nonsingularity at one point. A simple control is a matrix with two equal first rows supported on the last three columns, two equal first columns supported on the last three rows, and bottom-right block $I+J$ of order three. It has rank four. No single edit at an existing nonzero position can succeed, since it cannot simultaneously separate the two equal rows and the two equal columns. Two edits suffice. Thus the dimension of the nullspace need not be the exact answer.

**Minimum edits to reveal some coefficient.** For a matrix of red-variable degree at most one per entry, take a field with more than $n+1$ elements. Try $n+1$ distinct nonzero red values and minimize the returned cost. This computes the least number of allowed multiplier changes making the determinant nonzero as a polynomial. Indeed a successful polynomial has degree at most $n$ and survives some point. Conversely at a nonzero point any selected position increment can be realized by changing one physical multiplier, dividing by that edge's nonzero red factor. This corollary does not identify a specific target degree.

## 3. Results on the fixed-order obstruction

We used the 286-vertex [packet graph](order-trap.md#2-a-286-vertex-example) with its specified edge ordering. The red count has degree at most nine for every assignment, because exactly nine active rows receive a free column. Work modulo 1,000,003 with exponent base 2 and shift one. The following are exact results at this numerical table.

| Moment setting | Rank of the 286 by 286 skew matrix | One edit can reveal a layer | Minimum number of joint edits at red value one | Counts revealed by that same set |
| ---: | ---: | --- | ---: | --- |
| 0 | 268 | No | 9 | 0 through 9 |
| 1 | 278 | No | 4 | 0 through 9 |
| 2 | 284 | Yes | 1 | 0 through 9 |

In each row the rank shown was constant at all ten interpolation nodes. The underlying bipartite special-column submatrix, which is independent of the red value, had deficiencies 9, 4 and 1. Hence fewer edits cannot reveal any red coefficient at the respective table. Indeed deleting or changing fewer columns leaves a special-column dependency for every red value. The algorithm found matching upper bounds with the same edits working for all ten counts.

For setting two, every one of the 648 special positions works individually. For example, adding one at zero-based physical edge 1 gives determinant coefficient 613,393 at red count four. The minimum-transversal algorithm chose edge 1285 instead and obtained coefficient 761,910. These are determinant coefficients with the bipartite sign convention.

**The limit.** Even the three-row matrix with rows $(Y,1,0),(1,1,1),(0,1,1)$ is nonsingular at one and has constant determinant $-1$. The two matchings with exactly one red edge cancel. Minimum cost zero for ordinary nonsingularity says nothing about that coefficient. The [general reduction](fullrank.md) shows the same issue at arbitrarily high order.

## 4. Reproduction

Run with CPython 3.13.17 and assertions enabled. No external packages are required.

~~~sh
python3 -B test_cofactor.py four
python3 -B test_cofactor.py random 192174 900
python3 -B test_minrepair.py grid 2
python3 -B test_minrepair.py grid 3
python3 -B test_minrepair.py random 190817 1000
python3 -B test_minrepair.py gap
python3 -B test_minrepair.py missed
for i in 0 1 2
do
    python3 -B test_cofactor.py repair "$i"
    python3 -B test_minrepair.py repair "$i"
done
~~~

The first two tests checked 5,787 signed coefficients and 52,338 physical partials against matching enumeration. In 434 queries a zero value had a nonzero derivative. The minimum-edit oracle expanded the determinant by permutations including all allowed formal increments. It agreed on 20,939 instances, including all labelled two-by-two zero-one arrays with arbitrary edit masks, all three-by-three arrays whose positions are fixed zero, fixed one or editable zero, and 1,000 seeded cases over four prime fields. These are internal finite checks. The reported jobs did not evaluate the large cubic construction as a dense matrix.
