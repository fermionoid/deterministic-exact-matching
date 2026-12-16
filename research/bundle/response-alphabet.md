# A sharp deterministic alphabet for bounded-degree factors of the first response

**Research draft for independent review.** This is a constructive counterpart of the [universal alphabet bound](palette.md) on a class that may have factorially many sign-reversing exchanges. It complements the [construction for few primitive trades](explicit.md). The new proof uses the algebra of the [first nonzero homogeneous part](response.md), without finding that part or its factors. It does not solve unrestricted [Exact Matching](https://chaoxu.prof/pages/open-problems.html). Developed with Codex for @fermionoid.

## 1. Result

Take simple ordered graphs with $N=2h$ vertices and one variable per possible unordered edge. Write $M=\binom N2$. Use the all-ones centre. On a feasible input let $H$ be the first nonzero homogeneous part of the target polynomial $P(1+X)$, with the target red count already extracted. On infeasible inputs $P=0$.

**Theorem.** Fix $b\ge1$. There is a deterministic list, depending only on $N,b$, of polynomially many tables with polynomially bounded integer entries. On any feasible input where every irreducible factor of $H$ over the rationals has degree at most $b$, at least one table gives a nonzero value of $P$. The number of distinct entries in each table is

$$
O_b\left(\sqrt{N/\log(N+2)}\right).
$$

The count is per assignment. A fixed constant in the order bound may depend on $b$. Neither the degree of $H$ nor the number of its monomials needs to be bounded. A nonzero constant needs no work. The same upper bound up to a factor of two works at a prescribed sign centre using normalized variables $a_e(1+X_e)$. For a universal list that centre must itself be fixed in advance.

**Sharpness.** On the disjoint squares used in [the lower bound](palette.md#6-the-lower-bound-from-disjoint-squares), the signed polynomial factors by squares up to a common sign. With the rows before the columns, the shift of each two-by-two determinant has zero constant and a nonzero linear part. Hence $H$ is a product of linear factors. The lower bound applies already for $b=1$. Small even orders or an extra forced edge do not affect the asymptotic claim.

The theorem is constructive in the sense of uniform polynomial time for each fixed $b$. Its exponent is large. The [numerical code](response.py) implements the shorter alternative proof without this alphabet restriction, not a traversal of the list below.

## 2. Vertex identities and reduction modulo primes

For a vertex $v$ let $\partial_v$ be the sum of the formal derivatives in the variables incident to $v$. Each monomial of $P$ contains exactly one such variable. Thus

$$
\sum_{e\ni v}(1+X_e)\partial_e P(1+X)=P(1+X).
$$

In degree $\deg H-1$ this gives $\partial_v H=0$. Equivalently, for a set $S$ of one fewer edges disjoint from the star, the coefficients of $S$ extended by one star edge sum to zero. For a set already touching the star every such extension vanishes. See [Response.lean](../Response.lean) for the finite sum identity. Only the star identities are needed here.

Write $H$ as a scalar times a product of primitive integral forms $F_i$ of positive degrees $d_i\le b$. Individual degrees add in a product, so the variable sets of distinct factors are disjoint. Each factor is homogeneous since the top and bottom degrees also add. All its monomials are partial matchings. Every choice of monomials from different factors produces a distinct monomial of the product. Finally $\partial_v F_i=0$ for each $v,i$, since differentiating different factors produces different multidegrees in their disjoint variable blocks. There are at most $h$ factors.

For any odd prime $p$, each primitive factor remains nonzero modulo $p$, though it might factor further. Each irreducible factor over the algebraic closure again has disjoint variables from its co-factors, is homogeneous and multilinear, has matching support, and satisfies every vertex identity by the same argument. In particular the polynomial is square-free. We reduce individual primitive factors, never the possibly divisible scalar content of $H$.

## 3. A second equation for a failed colouring

Let $F$ denote one of these reduced nonzero forms of degree $d$. Define

$$
D F=\sum_e X_e^2\partial_e F .
$$

**Claim.** $F$ and $DF$ have no common nonconstant factor over the algebraic closure of the field of odd characteristic.

For an irreducible factor $J$ of $F$, a common divisor $J$ would require $J$ to divide $DJ$, by the product rule and square-freeness. If $I$ is the set of variables of $J$, comparison of the coefficients of $X_e^2$ for every $e\in I$ then forces

$$
DJ=\left(\sum_{e\in I} X_e\right)J.
$$

Indeed $\partial_e J$ is nonzero and is the coefficient of $X_e$ in $J$. The quotient would be homogeneous linear. The same coefficient comparison rules out $DJ=0$ and variables outside $I$ cannot enter.

Apply $\partial_v$ to the identity and use $\partial_v J=0$ and commutation of partial derivatives. It follows that

$$
2\sum_{e\in I,\ e\ni v} X_e\partial_e J
=|\{e\in I:e\ni v\}|\ J.
$$

On each monomial the multiplier on the left is either zero or two. These differ in odd characteristic. Thus for any vertex $v$ touched by a variable of $J$, **every** monomial of $J$ covers $v$. Now remove an edge $uv$ of one monomial and look at the coefficient of the remainder in $\partial_u J$. The only way to cover the same vertex set again is to restore $uv$, because the graph is simple. That coefficient is nonzero, a contradiction.

Suppose a colouring identifies all variables of each colour and makes $F$ the zero polynomial. Then $DF$ vanishes under the same identification, by the chain rule for the sum of derivatives in each class. Our goal is to use this pair of coprime equations to make failure cost order $1/p^2$ per factor. A direct independent choice from $p$ colours at every edge would use too much randomness for explicit enumeration.

## 4. A polynomial list of first colourings

Here and below the ordinary polynomial root bound is that a nonzero polynomial of degree $D$ on a Cartesian grid with common side length $p$ vanishes on at most a $D/p$ fraction. This follows by induction on the variables. Coefficients may lie in an extension of the field containing the grid.

Put $D=2b(b+1)$. Assign to $2M$ positions nonnegative integer codes $w_i$ such that multisets of the same size at most $D$ give distinct sums. Use the power sums of [the exponent construction](response.md#2-one-system-of-exponent-labels) with $D$ in place of $b$. Only its secondary codes are used. Let $W$ be their maximum, polynomial in $M$ for fixed $b$.

Take a field extension $K$ of the field with $p$ elements of least degree such that $|K|>p^2 D(W+1)$. For each $\alpha\in K$ and each base-field linear functional $\lambda$ on $K^2$, colour position $i$ by

$$
c_i=\lambda(\alpha^{w_i},\alpha^{w_{M+i}}),\qquad 0\le i < M .
$$

Use $0^0=1$. This is a list of $|K|^3$ colourings. A vector-space basis gives an explicit enumeration of the functionals.

### A resultant bound

Write $G=DF$. For formal vectors $u,v$ consider the two homogeneous binary forms $F(xu+yv)$ and $G(xu+yv)$. Their homogeneous resultant $R(u,v)$ is nonzero as a polynomial and has total degree at most $2d(d+1)$. For the degree bound use the Sylvester determinant, homogeneous of degrees $d+1$ and $d$ in the two groups of coefficients. To see nonvanishing, work over the algebraic closure and fix a direction $u$ where both forms are nonzero. Then $F(v+tu)$ and $G(v+tu)$ are coprime in the polynomial ring on $v,t$ by invertible translation. Over the fraction field in $v$ they remain coprime in $t$, and their leading coefficients do not vanish. Their univariate resultant is therefore nonzero, as required.

Substitute $u_i=\alpha^{w_i}$ and $v_i=\alpha^{w_{M+i}}$. The multiset property preserves this nonzero homogeneous resultant. Its degree in $\alpha$ is at most $DW$, so the exceptional fraction is below $1/p^2$.

For any remaining $\alpha$, consider the two forms in the coordinates of the functional $\lambda$ obtained by plugging the $c_i$ into $F,G$. They are still coprime. After scalar extension the image of the evaluation map contains the entire plane spanned by $u,v$, by taking the two coordinate projections $K^2\to K$ and their linear combinations. A nonconstant common homogeneous factor would restrict either to zero or to a nonconstant common factor on that plane. Both possibilities contradict the resultant. The same argument also ensures that both restricted forms are nonzero.

### Counting common zeros

Choose $p>b+1$. Among base-field directions in the space of functionals there is now one where the first restricted form does not vanish. Use that direction as the last coordinate axis. As a polynomial in the last coordinate, the first form has a fixed nonzero leading coefficient of degree $d$. Take the resultant of the two forms in that coordinate using their actual degrees. It is nonzero in the other coordinates by coprimality, and has degree at most $2d(d+1)$. A common zero requires a zero of this resultant, and on any resulting line at most $d$ values of the final coordinate can solve the first equation. This proves a bound $2d^2(d+1)/p^2$ for the fraction of common zeros.

Combining the two stages, the chance of killing a given factor by identifying variables of the same primary colour, even just modulo $p$, is at most $C_b/p^2$ where $C_b=1+2b^2(b+1)$. A factor killed over the integers is certainly killed modulo $p$.

## 5. Repairing a logarithmic number of failed factors

Take $k=\lceil\log_2(M+2)\rceil$ and choose a prime $p$ within a constant factor of

$$
\max\{b+2,k^b,\sqrt{C_b h/k}\}.
$$

Averaging over the first list gives a colouring for which at most $k$ factors vanish identically after identification over the integers. The algorithm need not know the good colouring or the failed factors. Every later colouring refines the first one, which preserves nonvanishing on good factors.

For each failed factor of degree $d$ use its symmetric multilinear polarization of order $d$ over the rationals, clearing denominators. Choose a tuple of $d$ primary buckets, with repetition allowed, on which the restricted tensor is nonzero. For instance take the bucket pattern of any nonzero monomial. A nonzero value on vectors constant on the final classes implies that the identified polynomial is nonzero, by polarization in characteristic zero.

Let $t_i$ count all slots assigned to bucket $i$ across these choices. Their sum is at most $bk$. We enumerate capacities $c_i'\ge1$, one per primary bucket, with the following guarantees for some member of the list.

$$
c_i'\ge t_i+1,\qquad \sum_i (c_i')^b=O_b(p).
$$

Use the [binary linear family and prefix construction](explicit.md#5-distributing-extra-labels-without-multiplying-the-alphabet-by-k) with $bk$ bits per row. The capacity is one plus the initial run of ones. As in that construction there is an extension element making every union of the prescribed prefixes and one whole row independent. In detail, for $D'=pbk$ bit positions an extension of size greater than $pD'2^{2bk}$ suffices by the polynomial root bound. Conditional on the prescribed ones, each row's remaining bits are fair and independent within that row. Its extra run $Z_i$ satisfies $\Pr[Z_i\ge u]\le 2^{-u}$. Therefore

$$
\mathbb E\sum_i (c_i')^b
\le 2^{b-1}\left(\sum_i t_i^b+p\sum_{u\ge0}(1+u)^b2^{-u}\right)
=O_b(p).
$$

Here $\sum_i t_i^b\le(bk)^b$ and $p\ge k^b$. Keep only allocations below the displayed bound, replacing the infinite sum if desired by $b!2^{b+1}$ using $(1+u)^b\le b!\binom{u+b}{b}$. Some good allocation survives.

### Contract one slot at a time

Use at most $b$ rounds. In each round give each variable of primary bucket $i$ another $\lceil\log_2 c_i'\rceil$ bits. In one failed factor take the next slot and fix all later slots temporarily to coordinate vectors at which contraction of the remaining nonzero tensor gives a nonzero linear form in this slot. We need one of the new bits, viewed as a zero-one vector supported on this bucket, to give a nonzero value to that linear form. This preserves a nonzero tensor for the next round. A finished factor needs no further action.

There are at most $t_i$ requests in bucket $i$ in a round. Divide each integer linear form by the largest power of two common to all its coefficients. The required nonzero evaluation follows from odd parity on its nonempty set of odd coefficients. An arbitrary bit vector meets at least half these parity requests for some choice, by averaging. Repeat on the unmet ones. The available number of bits is enough since $2^{\lceil\log_2 c_i'\rceil}>t_i$. For each active factor designate one successful bit. This gives at most $k$ consistent binary linear equations per round.

The [binary linear family](explicit.md#4-a-small-family-for-binary-linear-constraints) on $M\lceil\log_2(bk+1)\rceil$ bit positions realizes every such consistent system. The full Cartesian product of $b$ rounds contains the adaptive choices in the proof. The number of final labels is at most

$$
\sum_i 2^{b\lceil\log_2 c_i'\rceil}\le 2^b\sum_i(c_i')^b=O_b(p).
$$

This argument uses fresh bits at each round and allows each factor to select its own contraction vector. Those vectors are only witnesses that the **same** refined colouring works. They need not be discovered or substituted by the algorithm.

## 6. From the labels to multipliers

For the successful refinement all identified factors are nonzero over the rationals, so their product remains nonzero. Give the labels multiset codes of degree $b$ as in §4, now with one code per label. Substituting powers of one formal variable with these exponents preserves each identified factor. Products are nonzero in a polynomial ring over a field even if different factors now use the same labels.

Use the numerical prime and grid construction of [§3 of the response test](response.md#3-numerical-tables-and-certified-witnesses). The maximum code and grid sizes are polynomial for fixed $b$. The coefficient bound still holds, since identifying variables never increases the sum of absolute coefficients. Every table is constant on its final classes before multiplication by any prescribed centre signs.

For fixed $b$ and $N$ growing, $k^b$ is eventually smaller than $\sqrt{h/k}$. Hence the claimed order follows. All auxiliary fields have polynomial size and can be built by the elementary procedure in [the trade construction](explicit.md#2-reducing-the-problem-to-simultaneous-comparisons).

### What is still missing

The proof uses simplicity when it restores a removed edge, and a fixed bound on factor degree for the size of the explicit family. Hidden dense determinants of growing order are handled by the larger-alphabet test in [the main note](response.md) but are not included here. The [cluster construction](response-lift.md) shows that the degree promise can fail very badly. The resultant, colour repair, and asymptotic arguments are paper proofs. No claim of a Lean proof of this theorem is made.
