# Going beyond strict modularity by bounded circuit projections

[Main transfer](tu-feasibility.md) · Further derivation for the same question

## Results and dependencies

There are two distinct ingredients in the Exact Matching notes. The directed deletion theorem is useful for arbitrary fixed group labels. A second, independent idea comes from [vector-projection.md][VP]. It applies to a **fixed number of extra integer rows whose values on individual TU circuits are bounded**. We prove its transfer to TU systems below, including the search for extreme points and the handling of binary right-hand sides.

The main conclusions concern feasibility and witness construction. Section 3.3 also gives an arbitrary-cost reduction and solves the cases of lattice index one or two under its structural assumptions.

1. Even without directed deletion, the feasibility part of [Aprile et al., Problem 1][Near] for an arbitrary TU base follows from the projection argument below. Consequently it covers matrices with **all** square subdeterminants bounded by a constant that become TU after deletion of a constant number of rows and columns. The cited paper proves optimization for a cographic case and a proximity theorem for more general bases. No priority claim is intended here.
2. With the main fixed-group feasibility result, the projection proof allows a simultaneous fixed finite abelian group constraint. This gives two sufficient conditions for the **maximal-minor** version of the question. One is a bounded-codimension TU subspace after deleting a bounded number of rows, in particular a TU submatrix after bounded row and column deletions. Another is a regular row matroid after bounded row deletions. In the latter case the given representation need not itself have equal nonzero maximal determinants.
3. None of these conditions has been established here for arbitrary $\Delta$-modular matrices. The two proofs of sufficiency do not assume that every matrix meets such a condition.

## 1. Projection theorem

Fix $k,D$ and a finite abelian group $G$ of order $q$, possibly trivial. Let $M$ be TU. Use binary data and integral bounds, possibly infinite. Write
$$
X=\{z\in\mathbb Z^N:Mz=b,\ \ell\le z\le u\}.
$$
Let $W\in\mathbb Z^{k\times N}$ satisfy $\|Wc\|_\infty\le D$ on every primitive signed circuit $c$ of $M$. For a given group label $\gamma$, target $r\in G$ and $d\in\mathbb Z^k$, we seek
$$
z\in X,\qquad Wz=d,\qquad \gamma^Tz=r. \tag{1}
$$
We assume a polynomial-time group-constrained TU feasibility oracle **only for $G$**. If $G$ is trivial, integral LP suffices. For nontrivial $G$, use the [main proof](tu-feasibility.md). Take $k,D\ge1$ without loss of generality, handling zero projection dimension by the oracle.

### 1.1 Polynomial-width boxes suffice

First find any rational $x$ satisfying the real relaxation with $Wx=d$, ignoring the group. If none exists, reject. A useful elementary observation is that a nonzero vector on a support-minimal ray of
$$
Mz=0,\quad Wz=0,\quad z\text{ in a prescribed closed orthant}
$$
can be scaled to a primitive integer vector with entries bounded by $C=(k+1)!\max(1,D)^k$. Indeed restrict to the support of this ray, where the combined kernel has dimension one. Let the kernel of the restricted $M$ have dimension $h$. Then $1\le h\le k+1$. Choose a column basis for the restriction of $M$. Its fundamental kernel basis consists of $h$ signed circuits with entries $0,\pm1$, scaled to have the identity on their free coordinates. The matrix of $W$ on those vectors has entries bounded by $D$ and rank $h-1$. Cofactors give an integer dependence of size at most $(h-1)!D^{h-1}$ per coefficient. The resulting bound on the **original** coordinates is $h!D^{h-1}$, so we use
$$
C=(k+1)!\max(1,D)^k
$$
throughout. This direct larger bound suffices and does not use any smallness of the entries of $W$ outside the kernel.

If (1) has a witness, take one minimizing $\|z-x\|_1$. The difference is a nonnegative real combination of at most $N$ such conformal integer rays by conic Carathéodory, restricting also to the support of the difference. If a coefficient is at least $q$, subtract $q$ copies of that ray from the witness. This preserves all equations, the group label and the interval bounds and strictly decreases the distance. Thus $\|z-x\|_\infty\le NqC$. Clip to this box, rounding the endpoints inward. Only the existence of a witness of (1) matters for this clipping. Below $X$ denotes the clipped TU system before imposing $Wz=d$ or the group constraint. All widths are now polynomially bounded.

### 1.2 An alphabet with independent choices

For any two integral points of $X$, their difference is a sum of conformal primitive circuits of $M$, with every subsum feasible from the first point. The total number of summands needed is at most the 1-norm of the difference, hence polynomial after clipping. They can be found one at a time. Choose a nonzero difference coordinate, prescribe its signed unit value, allow the other coordinates to be zero or their signed units in the conformal orthant, and minimize the sum of absolute values under $Mc=0$. This is a TU LP with a linear objective on the orthant. An integral optimum has circuit support because otherwise the conformal decomposition would contain a smaller signed circuit through the prescribed coordinate. Subtract and repeat.

For points of the same group label, partition these circuits into subsequences each with zero group sum and length at most $q$. Any list of length at least $q$ has a nonempty zero-sum subsequence of length at most $q$ by repeated prefix sums. The final shorter list also sums to zero. Each resulting packet can be selected independently, retains the group label and has projection change of infinity norm at most $D'=qD$. This step is the only change needed in the geometric interpolation to keep a nontrivial group constraint throughout.

### 1.3 Directions independent of the modulus

For an integer $L>0$ to be chosen let
$$
F=\{Wz:z\in X,\ \gamma^Tz=r,\ Wz\equiv d\pmod L\},\qquad P=\operatorname{conv} F.
$$
Let $S=\{v\in\mathbb Z^k:0<\|v\|_\infty\le D'\}$, $s=|S|$. For an edge between two distinct vertices choose witnesses and use the packets just described. If some nonzero change $v$ occurs at least $L$ times, selecting those $L$ packets, or their complement, gives points of $F$ whose sum equals the sum of the endpoints. Both lie on the edge by the supporting-face property. Thus the edge is parallel to $v$. Otherwise the edge difference has norm at most $s(L-1)D'$ and is coordinatewise divisible by $L$. Its primitive direction has norm at most $sD'$. In both cases all primitive directions belong to the constant set
$$
\mathcal T=\{v\in\mathbb Z^k:0<\|v\|_\infty\le sD'\}.
$$

### 1.4 Computing the vertices without an optimization oracle for the group

Enumerate the realizable strict sign patterns of dot products with $\mathcal T$. For each take one integral vector $h$ realizing the pattern, by fixed-size rational feasibility with unit sign margins and clearing denominators. Every vertex uniquely minimizes some such objective on $P$. A generic perturbation of an exposing objective avoids all walls, and signs along adjacent edges suffice for strict optimality. This includes a lower-dimensional polytope, and a singleton requires just one test.

Fix $h$ and put $a=W^T h$. Minimize $a^Tz$ over the clipped TU relaxation without either residue restriction, obtaining an integral minimizer $z^0$. If $F$ is nonempty, decompose the difference from $z^0$ to a witness attaining any point of $F$. The circuit labels in $G\times(\mathbb Z/L\mathbb Z)^k$ can be shortened by deleting zero-sum subsequences to at most $qL^k-1$ terms. All individual costs are nonnegative from the LP optimum. Hence a minimum over the specified class lies at excess at most
$$
H_h=(qL^k-1)\|h\|_1D
$$
above the ordinary optimum.

Use an integral optimal LP dual. It exists since the matrix of equality rows, their negatives and signed units is TU and the objective is integral. Equivalently take integral reduced costs $\rho=a-M^T\pi$ so that the excess is
$$
\sum_{\rho_i>0}\rho_i(z_i-\ell_i)+
\sum_{\rho_i<0}(-\rho_i)(u_i-z_i).
$$
Use the clipped bounds here. Enumerate all nonnegative integral departures at the coordinates with nonzero reduced costs and total excess at most $H_h$. At most $H_h$ such coordinates depart from the indicated ends. **Fix all the others with nonzero reduced cost at their ends as well**. The resulting systems still use a TU matrix. There are polynomially many for the fixed constants.

On each such box slice the objective is constant and in fact $Wz$ is constant over all its integral points. A conformal circuit between two of them is zero on the fixed coordinates and hence has zero scalar cost. By the choice of $h$ this forces its vector gain to be zero. Invoke the $G$-only feasibility oracle once on the slice. If it gives a witness, test the congruence of its projection directly. Keep the least cost successful point for each $h$. This finds all vertices or proves emptiness. The larger product group appears only in the length argument. In particular **when $G$ is trivial this entire search uses ordinary LP only**.

### 1.5 The interpolation modulus

We include the arithmetic from [the matching draft][VP] to specify why the modulus is independent of the data. For every $v\in\mathcal T$ and every multiset of packet gains with sum $t v$ for a positive integer $t$, we can partition it into groups with sums $jv$, $0\le j\le B$, where
$$
B=(s+1)k!(sD')^k .
$$
Drop zero gains. Adjoin $t$ marked copies of $-v$, distinguishing this type even if already present in $S$. Break the nonnegative multiplicity vector into indecomposable integer kernel elements of the matrix with these $s+1$ columns. Each indecomposable element has bounded coordinates. A primitive nonnegative extreme ray has support of size at most $k+1$ and coordinates bounded by $k!(sD')^k$ by cofactors. An integer indecomposable element is a conic combination of at most $s+1$ such rays, with all multipliers below one unless it is a ray generator itself, since one could otherwise subtract a generator. Its marked multiplicity gives $j$.

Set $P_0=\operatorname{lcm}(1,\ldots,B)$ and $M_0=BP_0$. If two points with witnesses of the correct group label are $x-\alpha v$ and $x+\beta v$ with positive integer lengths divisible by $M_0$, the projection $x$ has a witness of that group label. Indeed the positive integers $j$ from the preceding partition have sum $\alpha+\beta$. While filling $\alpha$ in batches of $P_0$, the remaining sum is at least $\beta\ge BP_0>\sum_{j=1}^B(P_0-j)$. Some $j$ occurs at least $P_0/j$ times, giving another batch. Selecting the indicated packets realizes $x$. In the actual algorithm use ordinary fixed-dimensional subset-sum dynamic programming on the explicit packets, storing predecessors. The number of packets is polynomial and the entries of each are bounded, so even signed partial sums fit a polynomial-size grid. No computation of a Hilbert basis is required.

For every pair of subspaces spanned by subsets of $\mathcal T$, one contained in the other in codimension one, take an integer normal orthogonal to the smaller space but not to the larger. Let $K$ be the lcm of the absolute nonzero dot products of all chosen normals with vectors in $\mathcal T$, taking 1 for an empty list. Set $L=M_0K^k$. These are finite functions of the fixed parameters.

If $d\notin P$ reject. Otherwise start at $x=d$ and at depth $i$ maintain $x-d\in(L/K^i)\mathbb Z^k$. For a nonvertex let $F_x$ be its minimal face. Move along an edge direction $v$ of $F_x$ from $x$ to both relative boundary points. If one endpoint is $x+\beta v$, choose a relative facet reached there and a vertex $z$ of it. With the selected normal $h$,
$$
\beta=\frac{h^T(z-x)}{h^T v}.
$$
The denominator is nonzero since $x$ is in the relative interior. Its absolute value divides $K$, and the numerator is a multiple of $L/K^i$. Thus both lengths are positive multiples of $L/K^{i+1}$, in particular of $M_0$. Recurse on both endpoints. Face dimension drops and depth is at most $k$. At a vertex a witness was computed in §1.4. Combine the endpoints by the preceding packet argument. Intermediate projections need not be in the original congruence class, but their witnesses keep the original group label. This proves the feasibility theorem. All polytope computations are in fixed dimension with a bounded number of vertices and rational data of polynomial bit length.

### 1.6 An objective that is also bounded on circuits

A fixed further scalar objective with bounded circuit gains can be appended to $W$, and for a polynomial-width box all its possible integer totals lie in a polynomial interval about any feasible starting total. Test them by the same feasibility theorem. For binary-width boxes first anchor at a real optimum of the relaxation with $Wz=d$. In the ray argument of §1.1 take a closest *optimal* integer witness. Each conformal ray is locally feasible at the real optimum in the forward direction, hence has nonnegative cost. Removing $q$ copies would preserve or improve optimality. This gives the same clipping bound. If the relaxation is unbounded below and an integer witness exists, a rational negative recession direction scales to an integer, label-preserving one. No bound on an arbitrary extra objective follows.

## 2. All square subdeterminants bounded, with a nearly TU base

Let $A$ have all square minors of magnitude at most $\Delta$ and suppose deleting $h$ rows and $k_0$ columns leaves a TU matrix, all three parameters fixed. Take any feasible real point and slacks for $Ax+s=b$, $s\ge0$. For a closest integer point in these extended coordinates, decompose the difference into at most $n+m$ conformal real multiples of signed primitive circuits of $[A\ I]$. Every such primitive vector has entries of magnitude at most $\Delta$ by cofactor expansion and the determinant bound. No multiplier can be at least one, as one could subtract a circuit while staying between the two points. Thus each exceptional variable has only $O((n+m)\Delta+1)$ integral values to try around its LP coordinate. This use of closeness is for feasibility only.

After fixing the exceptional columns, introduce nonnegative slacks for all rows. The core equalities have a TU matrix $M=[T\ I\ 0]$. The other $h$ equalities give $W$. For each circuit of the core, a row of $W$ on that circuit is a subdeterminant up to sign. To see this, use independent core rows on the circuit support of rank one less than its size, expand along the extra row and use TU to normalize the circuit. This includes single slack columns not used by $M$. Thus $D=\Delta$ works. Section 1 with trivial $G$ proves feasibility and constructs a witness. This argument is independent of DD and the balanced marker-tree proof. See also [Aprile et al., Lemma 3, Problem 1 and Theorem 4][Near] for the formulation and a stronger proximity result. When the exceptional rows and columns are not specified, enumerate the bounded sets and test the residual matrix for TU.

## 3. Only maximal minors bounded

Hereafter $A$ has $n$ columns, column rank $n$, and $|\det A_I|\le\Delta$ for all $n$-row bases. The determinant bound is a promise. In this section and the next we use the main group theorem.

**Slack closeness.** For any real feasible $x^*$, if an integer solution exists there is one with
$$
\|A(x-x^*)\|_\infty\le n\Delta. \tag{2}
$$
Take an integer feasible point minimizing $\|A(x-x^*)\|_1$. The cone of directions with outputs conforming to $A(x-x^*)$, including equalities on zero entries, is pointed because $A$ is injective. An extreme ray is annihilated by $n-1$ independent rows. Their signed cofactor vector, with sign adjusted to the ray, is an integral generator, not necessarily primitive, whose outputs under every row have magnitude at most $\Delta$. Decompose the difference into at most $n$ such rays with nonnegative real multipliers. Any multiplier at least one would permit subtracting its generator from $x$, improving the chosen distance while staying feasible. This proves (2). The original coordinates themselves need not be close.

For any row basis $B$, put $y=Bx$, $\delta=|\det B|$. Then $y$ must be integral with zero class in $\mathbb Z^n/B\mathbb Z^n$, a group of size $\delta\le\Delta$. Every entry of $AB^{-1}$ is a multiple of $1/\delta$ of magnitude at most $\Delta/\delta$, and in fact every square minor has magnitude at most $\Delta/\delta$, by completing with basis rows. The box from (2) gives a polynomial range for each coordinate of $y$.

### 3.1 A supplied TU subspace of small codimension

Delete a fixed number $h$ of rows, leaving $N$ with rank $r$. Suppose the column space of $N$ contains the column space of a supplied full-column-rank TU matrix $U$ on the same row set with $d$ columns and $r-d\le k_0$ fixed. This holds if deleting a further $k_0$ columns leaves a TU matrix, by taking a column basis of what remains. For bounded row and column deletions one can find the sets by enumeration and TU testing.

Pick $d$ rows $J$ with $U_J$ nonsingular. Replace $U$ by $U U_J^{-1}$, still TU, with identity on $J$. The rows $N_J$ are independent because $U$ is in the column space of $N$. Extend them to a row basis $N_{J\cup F}$ of $N$ and then to a basis $B$ of $A$ using a set $E$ of deleted rows. In basis coordinates enumerate the integer values of
$$
a=y_F-U_F y_J,\qquad e=y_E .
$$
There are at most $k_0+h$ coordinates, each ranging over an interval of length polynomial in $n,\Delta$ around its real value at $x^*$ by (2) and $|U_{ij}|\le1$. The notation indexes the basis coordinates by their original row names.

With these fixed, write $z=y_J$. On every retained row the value is
$$
NB^{-1}(z,U_F z+a,e)^T=Uz+NB^{-1}(0,a,e)^T,
$$
where the parenthesized tuples mean column concatenation. Indeed $Uz$ has a preimage under $N$ with exactly the indicated $J,F$ values in its linear part. Any $E$-coordinates can be prescribed independently because the $E$ rows extend a basis of $N$. The retained inequalities now have TU left side $U$. Floor the shifted right-hand sides for integer $z$. Impose also the fixed group constraint on $y$ by substituting the same formula. For each deleted row guess its integral value in the interval from (2) and below its upper bound. The equalities for those values become a fixed number of integral extra rows after multiplication by $\delta$.

**Why these new rows have bounded gains.** Let $g$ be the $z$-part of a signed circuit of $[U\ I]$. It satisfies $\|Ug\|_\infty\le1$. Since $U$ contains identity rows, the rows of $U$ vanishing on $g$ have rank at least $d-1$. Otherwise there is another independent kernel direction preserving all the zero output and zero input positions, contradicting circuit minimality. The zero-dimensional case needs no circuits.

Put $v=B^{-1}(g,U_F g,0)^T$ and let $R$ consist of $N$ and the extending rows $E$. Then $Rv=(Ug,0)^T$. The rows of $R$ vanishing on $v$ have rank at least $d-1+n-r$. The corresponding rows of $N$ have at least the rank of their restrictions to the subspace $U$, and $E$ is independent modulo $N$. The cone of directions conforming to $Rv$ therefore has dimension at most $r-d+1\le k_0+1$. Decompose $v$ into at most that many extreme cofactor rays of $R$. As in (2), their outputs on all rows of $A$ have magnitude at most $\Delta$. Each multiplier is at most one because its ray has at least one nonzero integral $R$-output and every entry of $Rv$ has magnitude at most one, with no cancellation. Hence for every deleted row $A_i$,
$$
|\delta A_i v|\le \delta(k_0+1)\Delta.
$$
This is the required fixed bound in §1. The argument avoids assuming that a small minor of the original $A$ has small magnitude. Lift a successful $z$ to $y$, then $x=B^{-1}y$, and check the original system. Conversely a close witness from (2) is included in the enumerations. The construction works also when $r<n$.

### 3.2 Regular row matroid up to bounded row deletions

Suppose deleting at most $h$ rows leaves a matrix whose *row matroid* is regular. The promise refers to the linear independence relations over $\mathbb Q$, not to the magnitudes in the supplied representation. If the retained rows do not span, add back enough independent rows to reach full rank. These are coloops of the enlarged restriction, so it remains regular. Call this restriction $R$ and choose a basis $B$ from it. Delete harmless zero rows after testing their right-hand sides.

Write $T=RB^{-1}$. There are positive rational row scalars $s_i$ and a TU matrix $U$ with identity basis rows such that
$$
T_{ij}=s_i U_{ij}/s_{B_j}. \tag{3}
$$
For a direct proof take the bipartite support graph of the nonbasis rows and basis columns. On each chordless cycle the indicated square minor of $T$ is zero. Indeed the corresponding basis exchange is dependent in a binary representation of the same regular matroid, since exactly two supported terms occur. Thus the two products agree in absolute value. Splitting cycles at chords gives compatibility of $|T_{ij}|=s_i/s_{B_j}$ around every cycle. Solve by propagation with a representative set to 1 in each component. To see why the signs of $T$ form a TU standard representation, compare with any normalized TU representation of the same matroid. On every chordless cycle the two signed determinant terms cancel in both, so sign ratios factor into row and column signs as in the marker-tree proof. One can check the hypothesis by constructing the scalings and testing the resulting sign matrix for TU. Only the forward implication is needed.

There are only constantly many scalar values after this normalization. Any two elements in a common connected matroid component lie on a common circuit, and can therefore be exchanged in some pair of bases. To see the exchange, extend the circuit minus one of the two to a basis and swap the two elements. The familiar component criterion can also be seen by a shortest path in the bipartite fundamental graph and eliminating its internal basis coordinates. By (3) the determinant ratio is the ratio of their scalars. Both absolute determinants are integers between 1 and $\Delta$. Thus all the normalized scalars lie in $\{a/b:1\le a,b\le\Delta\}$.

Partition the rows into scalar classes $C_1,\dots,C_t$ in decreasing order and the basis positions into corresponding sets $J_j$. The diagonal blocks $T[C_j,J_j]$ are TU and contain their own identity rows. The stacked off-diagonal part has bounded rank, as follows. Let $S_j=C_1\cup\cdots\cup C_j$, and let $\lambda(S)=r(S)+r(R\setminus S)-n$. Greedy bases in decreasing and increasing order of the log scalars maximize and minimize their sum. For the prefix $S_j$ their counts are $r(S_j)$ and $n-r(R\setminus S_j)$ respectively. Telescoping their log-weight difference gives
$$
\sum_{j<t}\log(s(C_j)/s(C_{j+1}))\,\lambda(S_j)\le\log\Delta.
$$
Here $s(C_j)$ denotes the common scalar. The inequality follows because nonzero basis determinants of $U$ have magnitude one, so the weight difference is exactly the log of a ratio of two absolute basis determinants of $R$. The scalar alphabet is finite, so $\sum_{j<t}\lambda(S_j)$ is bounded by a function of $\Delta$ alone. For $\Delta=1$ there is only one class.

On the rows of $C_j$ the rank outside $J_j$ equals $r(C_j)-|J_j|$ by the identity rows. Moreover
$$
r(C_j)-|J_j|\le
[r(S_j)-|B\cap S_j|]+[r(R\setminus S_{j-1})-|B\setminus S_{j-1}|].
$$
For instance the contributions of the basis rows in $S_{j-1}$ and outside $S_j$ to the two ranks, modulo the span of $C_j$, sum to at least $n-r(C_j)$ because together with $C_j$ they span. Rearranging gives the displayed inequality. Summing gives $\sum_j(r(C_j)-|J_j|)\le\sum_{j<t}\lambda(S_j)$.

Set $T_{\rm diag}$ to the block diagonal part and $F=T-T_{\rm diag}$. Enumerate the values of an independent row basis of $\delta F$ on $y$, and of the at most $h$ extra rows of $\delta A B^{-1}$ outside $R$ on $y$. These are integral linear forms with entries bounded by $\Delta$, and (2) gives polynomial intervals around their LP values. The number of forms is bounded. Restore the other $F$-values by linear dependence. Shift them to the right of the retained inequalities and floor the resulting bounds. Keep the guessed forms as exact equalities, and impose the basis-lattice group constraint.

A circuit of $[T_{\rm diag}\ I]$ lies in just one block. In that block the input direction $g$ is annihilated by $|J_j|-1$ independent local rows, by the identity-row argument in §3.1. Its signed cofactor vector is $g$ up to sign. On this block each guessed row is zero or the restriction of a row of $\delta A B^{-1}$. Its value on $g$ is therefore bounded by $\Delta$ by appending it to those local rows, expanding the determinant and using the normalized minor bound. A block with no columns only imposes constant tests. Section 1 now applies. Lifting to $x$ and the converse close-witness argument are as before.

**Example.** The single column $(2,3)^T$ has a regular row matroid but is not strict. Choose basis 2, so the normalized rows are $1,3/2$. The scalars can be $1,3/2$. The second row is the only off-diagonal form, the lattice is parity, and one guesses $3y$ near the LP value. This is a small illustration of the construction, not the reason for the bound.

### 3.3 A sharper reduction when there are no exceptional rows

In §3.2 with $R=A$, one can keep an arbitrary linear objective and reduce to polynomially many TU problems with a group of order
$$
g=\gcd\{|\det A_I|: \det A_I\ne0\}.
$$
This is the index of the column lattice in its saturation. In particular for $g=1$ even arbitrary-cost optimization reduces to ordinary LP. For $g=2$ it reduces to the known [bimodular optimization algorithm](https://doi.org/10.1145/3055399.3055473). For larger $g$ this statement alone is a reduction, not a solution of unrestricted optimization.

First take a real optimum, treating infeasibility and negative recession as in [the optimization note](conditional-optimization.md). If a finite integer optimum exists, choose one minimizing the 1-norm of the output difference to that real optimum. The bound (2) holds verbatim. Each conformal ray is locally feasible forward at the LP optimum and hence has nonnegative cost. Subtracting a whole ray from the integer point would then improve either its objective or the chosen distance.

For each ordered pair $i\ne j$ choose a row basis of the block $U[C_i,J_j]$ and guess its integer values on $y_{J_j}$ in the ranges given by (2). There are at most $(t-1)\sum_i(r(C_i)-|J_i|)$ such guesses of scalar values, since each block has rank at most the corresponding off-diagonal row rank. Each is bounded in displacement by $n^2\Delta$ because the coefficients are $0,\pm1$. The equalities can be imposed inside column block $J_j$ using rows of $U[:,J_j]$. Together with the diagonal constraints this is still TU, by restriction and signed duplication of rows. The guesses determine every off-diagonal contribution by (3). For a fixed guess the full output has the form
$$
Ax=T_{\rm diag}y+f
$$
for a known rational constant vector $f$. Reject nonintegral $f$ since every true output and $T_{\rm diag}y$ must be integral.

Use Smith normal form on $A$ to write $A=V H$ with $V$ an integral basis of the saturated column lattice, $|\det H|=g$, and $P V=I$ for some integral left inverse $P$. Indeed if $L A R=[D;0]$ in block-row notation, take $V$ to consist of the first $n$ columns of $L^{-1}$, $P$ of the first $n$ rows of $L$, and $H=D R^{-1}$. The product of the invariant factors is the gcd of maximal minors. On the fixed slice $o=T_{\rm diag}y+f$ already belongs to the rational column space of $A$, because $o=AB^{-1}y$ there. It is integral. Hence $o$ belongs to the integer column lattice exactly when
$$
Po\in H\mathbb Z^n.
$$
This is one group constraint of order $g$ on $y$, and the original cost is the rational linear form $c^TB^{-1}y$, which can be scaled to integral coefficients by $\delta$. When $g=2$, writing the parity constraint as an equality with one extra variable of coefficient 2 and duplicating it with opposite signs gives a strictly bimodular system. If there is a negative LP recession direction, first run the analogous feasibility reduction around any real feasible point. Any integer feasible point can then be sent unboundedly far in an integral multiple of that direction.

The same index reduction works in §3.1 if $h=0$. There are no extra projection rows, the output is $Uz+f$ after fixing the residual coordinates, and the identical saturation argument applies. The test $g=1$ does **not** require a basis of determinant one. For instance the rows $(2,0),(0,3),(5,5)$ give absolute determinants $6,10,15$ with gcd one.

### 3.4 An arithmetic sufficient condition for a regular row matroid

Let $\mathcal D$ be the positive absolute basis determinants of an integral full-column-rank matrix and let $\mathcal P=\{ab:a,b\in\mathcal D\}$. If no two members of $\mathcal P$, allowing repetitions, sum to a member of $\mathcal P$, the row matroid is regular.

Here is a direct pivot verification. With any row basis normalized to the identity, each entry is a signed basis determinant divided by the basis determinant. The same holds for each square minor. A two-by-two submatrix with four nonzero entries must have zero determinant. Otherwise multiplying its determinant identity by the square of the basis determinant produces a relation of three signed nonzero members of $\mathcal P$, which is excluded. Consequently at every single basis exchange the zero pattern of the pivot update agrees exactly with Gaussian pivoting modulo two on the support matrix. In the update of a nonpivot position, one nonzero term survives, two vanish by the identity just proved, and two zeros stay zero. The pivot row and column also preserve agreement. Starting at one common basis, follow the connected basis-exchange graph in either representation. Each next exchange is possible in both or neither, so the binary support represents exactly the rational matroid. A binary matroid representable over a field of characteristic different from two is regular by Tutte's characterization. Equivalently one can obtain the TU signing directly. Propagate the positive scalings as in (3) using the now established binary representation to force cancellation on chordless cycles. In the scaled sign matrix, two nonzero terms in a pivot update must still cancel, because row scaling and basis normalization preserve zero patterns under exchanges. Thus all standard entries remain $0,\pm1$ after every pivot, all nonzero basis determinants have equal magnitude, and the initial identity block gives TU.

Examples include all $\mathcal D$ consisting of odd numbers and any two values $a<b$ with $b\ne2a$. In the latter case divide products by $a^2$ and put $u=b/a>1$. The possible values are $1,u,u^2$. An additive relation would require $u=2$, $u^2=2$ or $u^2=1+u$. The last two have no rational solution. For prior work on the two-magnitude case see [Glanzer, Stallknecht and Weismantel](https://doi.org/10.1007/s10013-021-00520-9), in particular their decomposition and standard-form optimization results. Their standard-form equality model and the column-rank inequality model should be distinguished.


## What remains open in this derivation

A completely general maximal-minor bound gives neither the TU subspace certificate used in §3.1 nor the binary representation used to deduce (3) by the arguments here. For example the four rows $(1,0),(0,1),(1,1),(1,-1)$ have rank two, all maximal minors of magnitude one or two, and every pair is independent. This rank-two matroid cannot be binary, as a two-dimensional binary space has only three nonzero vectors. The example refutes a direct assertion of regularity, not a bounded-deletion theorem. Likewise the present projection algorithm controls only bounded circuit gains. An arbitrary binary cost can have an arbitrarily large gain even on a single TU circuit.

## References

* [Fixed-revision vector projection draft][VP], §§1–4, for the direction bound, lattice spacing and recursive line interpolation.
* [Aprile, Fiorini, Joret, Kober, Seweryn, Weltge and Yuditsky, *Integer programs with nearly totally unimodular matrices: the cographic case*][Near], especially Lemma 3, Problem 1 and Theorems 1 and 4.
* [Nägele, Nöbel, Santiago and Zenklusen, *Advances on strictly Δ-modular IPs*](https://doi.org/10.1007/s10107-024-02148-2), Lemma 8 for the basis lattice in the strict case.

[VP]: https://github.com/fermionoid/deterministic-exact-matching/blob/777ae2817e4f9a86ff0a06b2fe44d5fd02395312/research/vector-projection.md
[Near]: https://arxiv.org/pdf/2407.09477
