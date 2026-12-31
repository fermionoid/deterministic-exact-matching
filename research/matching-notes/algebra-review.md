# Algebra behind the proposed prime bound

The [pinning note](prime-pins.md) gives an implication from five inputs. This companion explains the role of S, A, O and L. It records a false shortcut we found in our own draft, an explicit counterexample and a replacement calculation. The replacement proves one local assertion. The simultaneous lifting and array assertions remain separate proof obligations.

## S. What the quotient argument must supply

Let $X$ be the endpoints of the positions in the second set, $U$ its complement, $R=-K^{-1}$. Normalize the response to $G_X=I$ and $G_U=-K[U,U]^{-1}K[U,X]$. Then $R[*,X]=G R[X,X]$ and the right factor is invertible. Each complementary subgraph is a union of reference positions.

A useful test is the following. If the two rows of position $i$ on $X$ have rank at most one, no allowed component contains both $i$ and a position of $X$. For if $b$ is the reference edge at a position in $X$, the derivative of its inverse entry with respect to the variable of $i$ is, up to sign, the corresponding two-by-two minor, hence zero. Inside a common allowed component the entry would be $\pm(\partial_b F)/F$, where $F$ is that component's Pfaffian. This polynomial is irreducible. Each vertex has degree one in its incident variables in the multigrading. Any factors must be homogeneous in these degrees, so each vertex belongs to just one factor. Each allowed edge joins two vertices in the same factor, which implies the assertion by connectivity. Vanishing of the derivative would force $F$ to divide $(\partial_b F)(\partial_i F)$. Both partials are nonzero, each of smaller degree. This is impossible over any of the odd characteristics in question.

The proposed $15e$ estimate uses the following additional local assertions about a quotient of dimension loss $e$.

1. Deleting at most $e$ positions or individual terminals can make all zero projections into zero response rows.
2. Among rank-one projected pairs whose given relation fails after that deletion, at most $13e$ projected lines can be in direct sum.
3. A cross block of rank $a$ admits a separation by at most $a$ positions.

Given these assertions, every pair still independent after the first deletion has two nonzero projections on one line. Choose a maximal independent set of failed lines. All the exceptional rows together have rank at most $13e+e$, so a second separation costs at most $14e$. For a deleted terminal also fix its mate, which removes columns from the response on $U$. The rank-one test handles the other pairs. Separation persists under further pinning since every completion can be extended by the pinned edges. Establishing the three local assertions uniformly is part of S.

## A. Why a first derivative can see a missing residue

Work in odd characteristic $q$ with $\epsilon^q=0$. The functional $\Lambda$ in the pinning note satisfies

$$\Lambda(\epsilon^{q-1})=1,$$

because $\epsilon^{q-1}=\sum_{j=0}^{q-1}(1+\epsilon)^j$. Suppose one has $q-1$ disjoint copies of a cycle statistic $v_i(\epsilon)$ with nonzero first-order coefficients and, for **every** subset $D$, the identities

$$\Lambda\left(P(\epsilon)\prod_{i\in D} v_i(\epsilon)\right)=0,\qquad P(0)\ne0.$$

Replacing every $v_i$ by $v_i-v_i(0)$ preserves vanishing by expanding the product. Its only surviving coefficient in the product is of degree $q-1$ and equals the product of the linear terms. This is a contradiction. The argument is valid for scalars in the coefficient field, and cannot silently allow scalars depending on $\epsilon$.

The proposed array argument uses mixed Pfaffian coefficients to supply such statistics as traces of products of two-by-two transfers on disjoint cycles. It must justify the copies and all the mixed identities. It then seeks a change of frame making a symmetric perturbation available in the form

$$B+Z\otimes J+\epsilon E+O(\epsilon^2),\qquad J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad Z=Z^\top.$$

The factor outside the Pfaffian must have nonzero constant term. If the constant matrix has kernel of dimension $2(q-1)$ and $E$ restricts to a nonsingular form on that kernel, eliminate a nonsingular complement. The remaining block is $\epsilon$ times the restriction plus terms of order at least two. Hence the Pfaffian starts at exactly degree $q-1$, again impossible.

The step to audit is the **converse rank test**. Failure to realize such a kernel must give either a common one-direction compression or a bounded-rank discrepancy after a traceless action. The proposed constants are $3r$ and $r$ with $r=64q$. The compression direction may require a quadratic extension. For example, if a minor of size $h$ in a quadratic matrix pencil has rank at most $r$ at an algebraic parameter of degree $d\ge3$, its determinant is divisible by the minimal polynomial to order at least $h-r$. Local elimination at that irreducible factor proves the multiplicity even for an inseparable root. For a generically nonzero minor, $3(h-r)\le2h$, hence $h\le3r$. This explains one degree bound. It does not produce the initial low-rank direction.

Two further obligations are to pass from separated to interleaved sets with the stated rank bounds and to obtain an effective finite threshold. The sampled submatrix has to support all these conclusions **at once**. A large-field specialization alone would miss the characteristic-$q$ requirement.

## O and L. From selected positions back to physical edges

In O one needs disjoint odd sets with only bounded excess of outside neighbors over the number of sets. The compression witnesses have to live in a separable extension for the proposed differentiation step. Counting exits in the pinning note begins **after** this structural step. A bound on the rank of a single cross block does not provide the odd sets by itself.

For L write $\nabla x=\delta x+xH^\top$ on rows and $\mathcal D Y=\delta Y+HY+YH^\top$ on matrices. If $B=\mathcal D R$ has rank at most $r$, then

$$\partial_e B=(\mathcal D+w_e)\partial_e R+(\partial_e H)R+R(\partial_e H)^\top.$$

The edge derivative of the selected negative inverse is a signed exterior product of two response rows, by differentiating the inverse. The derivative of a matrix of rank $r$ has rank at most $2r$ by differentiating a rank factorization. The first term on the right has rank at most four. The proposed lifting argument needs a **common** small quotient to handle every $e$, since the exceptional blocks of $\partial_e H$ may depend on $e$.

One ingredient is that $\delta^q=\delta$. The $q$-th iterate is a derivation in characteristic $q$ and agrees with $\delta$ on each variable. Thus $\nabla^q-\nabla$ acts linearly, by a block matrix $P^\top$. The induced exterior action satisfies

$$PR+RP^\top=\mathcal D^{q-1}B-B.$$

The right side has rank at most $(2^{q-1}+1)r$. On the exterior square of a single position the traceless connection acts by scalar differentiation, so each block of $P$ is traceless. The intended quotient kills the row spaces of the first $q$ iterates of $B$ and the exceptional positions of $P$. Controlling their support, classifying the surviving local relations and lifting them to one physical deletion are the substantive requirements in L.

## A failed implication and its repair

An earlier step tried to pass from an alternating cycle meeting one observed pair to a simple alternating path between artificial terminals containing a chosen edge. Here is the obstruction, also in [the rational check](check_algebra.py).

Take physical vertices $0,\ldots,7$, with reference edges $i(i+4)$ for $0\le i<4$. Each pair $(i,j)$ in the list below adds the physical edge $\{i,4+j\}$.

```text
(0,1) (1,2) (2,0) (2,1) (3,2) (1,3) (0,3) (3,0)
```

Attach pendant terminals $8,9,10,11$ at $0,4,3,7$ respectively. The cycle $0,5,1,6,2,4,0$ meets only the first observed pair. It uses $\{1,6\}$. None of the six simple alternating terminal paths uses this edge. Indeed enumeration extends from each terminal alternately outside and inside the matching, forbids repeated vertices and identifies reversal. The program also assigns consecutive edge values starting at two in the displayed order (reference edges first), builds the skew matrix and uses rational elimination. Modulo the line spanned by the sum of the response rows at 1 and 6, these two rows are dependent and every path edge has independent rows.

**Local replacement.** For a surviving observation $o$, take the two columns of the actual negative inverse on the current physical graph, with no projection. On a cycle through $o$ every edge has independent endpoint rows on these columns. To prove this, set all variables off the cycle and reference edges to zero. Two distinct signed monomials $U,V$ remain on the cycle, with $U$ the reference term. Up to a fixed sign the source entry is $U/[x_o(U+V)]$. Its derivatives for the source edge, another reference edge, and a flipped edge respectively are

$$
-\frac{U^2}{x_o^2(U+V)^2},\qquad
\frac{UV}{x_ox_e(U+V)^2},\qquad
-\frac{UV}{x_ox_e(U+V)^2}.
$$

These are nonzero rational functions. The specialization commutes with differentiation in the retained variable and has nonzero denominator. Each derivative is the corresponding determinant up to sign. This proof works with one observation and with two parallel edges. It concerns the unprojected response after a particular deletion. If two deletion batches are united, only **survival of the cycle** is inferred separately in each batch. One may not transport arbitrary response relations to the union.

The [finite tests](checks.md) cover this obstruction and the sign in the final summation. For the proposed global rank and lifting arguments see the [proof guide, §§5–7](prime-guide.md). Those steps still require mathematical review.
