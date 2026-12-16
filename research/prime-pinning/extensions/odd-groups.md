# A conditional extension of prime pinning to odd abelian p-groups

**Scope.** This is a new proof proposal prepared for @fermionoid with Codex, after reading [@syoummer's PR 2][pr]. It is not a result claimed by the contributor. It uses the [bipartite structural draft][fixed] and specified machinery of the PR. The [scalar proof draft](../README.md) and [geometric check](array-check.md) discuss the rational-array input. A multivariable transfer needs its own review. The argument below is conditional on those inputs. It does not follow just by using a prime-modulus algorithm repeatedly.

## 1. Statement and dependencies

Fix an odd prime $p$ and a nontrivial finite abelian group

$$
\Gamma=\bigoplus_{j=1}^d\mathbb Z/Q_j\mathbb Z,\qquad Q_j=p^{a_j},\quad a_j\ge1 .
$$

Take a loopless undirected multigraph, with separate parallel edges, an edge labelling by $\Gamma$, and any supplied perfect matching $M$. Subtract vertex potentials making every edge of $M$ zero. Call the remaining set of perfect matching totals $A$, so $0\in A$.

**Proposed structural implication.** If $A\ne\Gamma$, pinning at most $b_\Gamma$ edges of $M$ suffices to make the surviving totals lie in a proper subgroup of $\Gamma$. Equivalently, some nonzero $\mathbb F_p$-linear combination of the coordinates modulo $p$ is constant on the surviving matchings. The bound depends on the group alone. For cyclic $\mathbb Z/p^a$ this guarantees constancy **modulo $p$**. Constancy modulo $p^a$ would be false for $a>1$, by arbitrarily many independent squares of gain $p$.

Use these inputs, at their stated strength.

1. **Bipartite input.** Theorem 2 of [fixed-group.md][fixed] for $\Gamma$, including the specified-reference interpretation after contraction. An existential bound suffices here.
2. **Graph input.** The separation lemma S of [partial_links.md][links], the odd-block implication O of [isotropic_cut.md][iso], and the rank-to-lift machinery of [additive_frames.md][frames], [additive_components.md][components] and [additive_lift.md][lift], with the component form of the final step [proved separately](component.md). The first two use no scalar label hypothesis. The lift will be invoked only for labels in $\mathbb F_p$.
3. **Rational-array input.** The local variation assertion used in [infinitesimal_transport.md, §2][arr] and [skew_compact.md, §§2–3][skew] with finitely many rational decorations of bounded individual degree. Specifically, take an ordered homogeneous limit of arrays with a distinguished skew matrix $R$ on paired positions. Its numerators and common denominator are multiaffine, a single variable update changes rank by at most two, and separated cross ranks are at least $2j-2$. Additional global or matrix entries have bounded individual degrees and the bounded-degree relation spaces are defined over a fixed finite field. For an unordered pair remove its blocks in **all** decorated matrices from the generated field, keeping the global variables. On the span of $1$, the pair entries and their quadratic products over the resulting field, take linear functionals killing $1$. Assume the images of the $R$ block are nonzero as a space, and two different neighbors on the same side have combined column span two. Only this rational statement and its full-row-rank and difference-quotient consequences are borrowed. The multiplication table of the decorations is immaterial to that statement. The simultaneous kernel test in odd characteristic below is supplied explicitly.

The last input concerns a specific proof technique. The scalar prime theorem on its own supplies no such array statement. See the [bounded-degree geometric check](array-check.md). The use of several variables, descent of a rational differential direction and subgroup concentration must all be justified anew.

## 2. Why a single component must carry every direction

For an induced graph on whole positions write $\lambda$ for the fewest pins making the generated subgroup of all totals proper in $\Gamma$. Write $\tau$ for the minimum number of pins making all totals zero. Each is relative to the chosen reference. Then $\tau\ge\lambda$. Work by induction on $(|\Gamma|,|A|)$ in lexicographic order.

**Relabelling in a subgroup.** If all matching sums are in a subgroup $H$ of odd-order $\Gamma$, they can be represented by $H$-valued edge labels. Indeed let $L$ be the integral span of matching differences and $\Lambda$ its saturation in $\mathbb Z^E$. The matching lattice inclusions $2\Lambda\subseteq L\subseteq\Lambda$ follow as in [prime-algorithm.md, §5][alg] from [Lovász's theorem in the regular multigraph form](https://www.andrew.cmu.edu/user/gc0v/webpub/Tjoins.pdf#page=3). Since $\Gamma/H$ has odd order, the original label map sends $\Lambda$ into $H$. Extend this map into $H$ by zero on a direct complement of $\Lambda$, which exists by saturation. Normalize again on $M$. Matching totals are unchanged, including on every extension by fixed reference edges. Rational spans via ordinary matching optimization and integer normal forms give a polynomial bit algorithm. This avoids any assumption about cycle potentials in a general graph.

If $A$ has nontrivial translation stabilizer $J$, pass to $\Gamma/J$. Its spectrum is still proper, and a proper subgroup pulls back to a proper subgroup. Now assume the stabilizer trivial and let $B_0\ge1$ bound the earlier induction cases. The singleton spectrum takes no pins. A graph on whole positions with $\lambda>B_0$ has spectrum exactly $A$ by induction on the number of attainable values. No disjoint nonzero-gain cycle can exist, since its gain would stabilize $A$.

**Concentration.** For each fixed deletion budget $u$, if $\lambda>u+g^2 2^g B_0$, where $g=|\Gamma|$, then after any at most $u$ pins there is an allowed component with $\lambda>B_0$. It has spectrum $A$, generates all of $\Gamma$ and contains all nonzero cycles. If $T$ is a smallest zero-forcing transversal, then at most the number of pins used of its positions lie outside that component.

To prove existence, assume every allowed component has $\lambda\le B_0$. Group them by the subgroup generated by their sums. For a class of at least $g$ components the sumset is that subgroup. Each component contains zero and generates it, so adding another strictly enlarges a nonempty proper set until it is full. There are fewer than $g2^g$ other components. On each, until the attainable set fills its current generated subgroup, spend at most $B_0$ pins to decrease the subgroup. The first step at the full group uses the supposition, later steps use subgroup relabelling and induction. At most $g$ steps per component are needed. Each final subgroup is realizable in its original component. If the groups together generate $\Gamma$ then the original spectrum was full. Otherwise we used at most $u+g^2 2^g B_0$ pins to reach a proper subgroup. Both conclusions contradict the assumptions. The remaining assertions follow from the trivial stabilizer and minimality of $T$, exactly as in the concentration proof of [fixed-group.md, §4][fixed]. In particular, the large component may depend on the deletion.

## 3. Sampling and an exit argument for subgroups

Suppose $\lambda$ can be arbitrarily large. Use concentration for any required fixed budget. The set $T$ above is arbitrarily large. Use S and the homogeneous rank argument of [prime-pins.md, §4][pins] to obtain arbitrarily large samples with the separated $2j-2$ cross ranks. This step requires no predetermined scalar direction.

We explain why the one-direction compression in O is impossible on any sufficiently large subcollection of the final observations with the stated rank exclusions. Take the numerical constants of [isotropic_cut.md][iso] for a fixed rank limit $c$. Let $B_\Gamma$ be the bipartite bound. Choose $s$ with

$$
s\ge4L(a_0+1),\qquad s-2La_0>D+B_\Gamma+1 .
$$

If there is such a compression on $s$ positions over a finite separable extension, O gives at least $s-2La_0$ marked observations in disjoint odd sets, at most one per set. Leave one reference exit per set and fix the excess, costing at most $D$. Each remaining odd set now uses exactly one exit. The exterior remainder is matched internally.

Use a bipartite option for **every physical exit together with every internal completion**, including alternative completions of the reference exits. The reference options use the reference completions. With the exterior remainder fixed, each option matching expands to a matching of the original graph. The missing group element is still missing. Apply the bipartite bound and impose just the corresponding at most $B_\Gamma$ physical exits. In the option graph the retained matchings have totals in a proper subgroup $H$ after normalization.

A pinned physical exit need not determine its internal completion. But the interior of its own odd set is now separated in the allowed graph, since each odd set must use exactly one exit. Each such interior has at most one marked position. The exterior remainder has none. By concentration the large component contains at least $s-2La_0-D-B_\Gamma>1$ marks. It is therefore in the unpinned part of the assignment. Any matching of this component alone can be extended by all other reference edges. This uses the actual pinned **options**, since their interiors are disjoint from the component. Its weight lies in $H$, contradicting generation of $\Gamma$.

This argument also works in the scalar prime case. It avoids applying a packing induction inside the odd blocks. The separation of the pinned interiors, and the availability of **all** unpinned reference-exit options, are both necessary.

## 4. Reading several first derivatives from one missing element

Let $k=\overline{\mathbb F_p}$, let $K=k(z)$ be the field of physical edge variables, and use the finite local algebra

$$
\mathcal A_K=K[t_1,\ldots,t_d]/(t_1^{Q_1},\ldots,t_d^{Q_d}),\qquad
S=\sum_j(Q_j-1).
$$

The monomials $\prod_j(1+t_j)^{v_j}$ for $0\le v_j<Q_j$ form the group basis. Let $\Lambda_0$ extract the coefficient of one missing element. The top monomial $\Theta=\prod_j t_j^{Q_j-1}$ is the sum of all group basis elements because $(1+t_j)^{Q_j}=1+t_j^{Q_j}$ before truncation. Thus $\Lambda_0(\Theta)=1$.

Twist edge variable $z_e$ by the basis element of its label. Write $P(t)$ for the twisted Pfaffian and $R(t)$ for the observed part of the negative inverse. For all sets $I$ of whole positions,

$$
\Lambda_0(P(t)\mathrm{Pf}\ R(t)[I])=0,\qquad P(0)\ne0 .
$$

The complementary matching extends by $M$. The coefficient of $t_j$ in $R(t)$ is $\delta_j R$, with $R=R(0)$ and $\delta_j=\sum_e (w_{ej}\bmod p)z_e\partial_e$. The number of decorations is fixed. The Frobenius power $Q_{\max}=\max_j Q_j$ kills the maximal ideal elementwise, so $1/P=P^{Q_{\max}-1}/P(0)^{Q_{\max}}$. All rational coefficients have bounded degree in each physical variable. The constant array has the multiaffine and single-variable rank properties. The coefficient relations are defined over $\mathbb F_p$.

Work in the ordered homogeneous limit of input 3, over the field $F$ generated by the decorations and $k$. Retain a fixed final sample of $m$ positions. In this limit the following operations are those of [skew_transport.md, §§2–4][transport] with the entire finite coefficient tuple in each cell. For clarity, each operation is linear over the coefficient field, never over the truncated algebra.

* In an unordered pair choose a basis of the constant, linear and quadratic entries over the field omitting that pair. A functional kills the constant and sends the remaining basis to freely chosen constants in $k$. Write $X_{ij}(t)$ for the image and $U_{ij}=X_{ij}J$ for $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$. Reverse orientation gives the adjugate. The common outside field argument permits simultaneous operations on finitely many pairs. Every specified pair must occur, so a simple cycle of length at least three gives its trace statistic $v_C(t)=\mathrm{tr}\ \prod_{ij\in C}U_{ij}(t)$ up to sign. Disjoint cycles give the products for every subfamily.
* Write $W$ for the $F$-span of all linear terms of these statistics, in the degree-one part of $\mathcal A_F$. The same span is generated avoiding any finite set of positions. Move one finite basis of cycles away from it by an order automorphism. The rank is unchanged and the moved span is contained in the original span. Thus one can realize successive prescribed linear forms in $W$ using linear combinations of centred statistics on disjoint supports. Expanding products is legitimate, since the linear combination coefficients are introduced after the mixed identities have been obtained.
* Order the variables by decreasing $Q_j$. Echelonize $W$ to obtain forms $u_i=t_i+\sum_{j>i}c_{ij}t_j$ at pivot indices $i\in I_0$, and set $u_j=t_j$ at nonpivots. The triangular substitution is invertible in the truncated algebra, since every later variable has at most the earlier nilpotence order. It preserves the top monomial. This follows also by taking the coefficient of the first variable in its highest degree, then the next successively. Put

$$
C=\prod_{i\in I_0} u_i^{Q_i-1},\qquad
S'=\sum_{j\notin I_0}(Q_j-1).
$$

A linear combination of products of centred cycle statistics has lowest term $C$ and terms of higher degree. Call it $\mathcal C(t)$. If all indices were pivots, this would give $\Lambda_0(P(t)\mathcal C(t))=P(0)\ne0$. Hence $S'>0$. Crucially $CW=0$.
* Span path transfers with at least one interior point, taking all coefficients together. A finite spanning list can be moved off any forbidden finite interior set while fixing its endpoints. Pairing two such paths with disjoint interiors gives a trace of a cycle. Therefore the determinant of every linear combination of those paths has first term in $W$, by polarization and invertibility of two. Choose invertible-at-zero transfers $D_i(t)$ to an auxiliary location. Existence follows from the local two-column condition. Either the generic edge transfer is invertible or two internally disjoint rank-one zigzags have independent directions at both ends and nonzero compositions. Their sum is invertible.
* Put $D=\mathrm{diag}\ D_i$, $D_0=D(0)$. For each symmetric scalar $Z$ the perturbation inside the Pfaffian can be taken as

$$
R(t)+D(t)(Z\otimes J)D(t)^\top+
\mathrm{diag}_i\big[Z_{ii}(\det D_i(0)-\det D_i(t))J\big].
$$

For off-diagonal variables use paths representing the product through the auxiliary point. Re-express each resulting transfer in its path span to avoid all other interiors, including those of $\mathcal C(t)$. The repeated-pair coefficient costs a factor $2!$. Deleting a whole position handles the fixed diagonal. This proves vanishing under $\Lambda_0$ with the exterior factor $P(t)\mathcal C(t)$. One may first choose the finitely many combinations for $\mathcal C(t)$ avoiding the sample, then the path representations for each term. The resulting identities refer to the same matrices.

Conjugate by $D(t)^{-1}$ on the left and its transpose on the right. The outside factor gains $\det D(t)$ with nonzero constant term. The constant matrix is $B+Z\otimes J$ where $B=D_0^{-1}R D_0^{-\top}$. At degree one, modulo $W$, there is a matrix $E_j$ for each nonpivot $j$,

$$
E_j=D_0^{-1}\left(\sum_i \alpha_{ji} R_i-A_jR-RA_j^\top\right)D_0^{-\top},\qquad R_i=[t_i]R(t).
$$

Here $\alpha_j$ extracts the $u_j$ coefficient of a linear form, the $\alpha_j$ are independent, and $A_j=([u_j]D)D_0^{-1}$ is block traceless by the determinant observation. The diagonal correction vanishes to degree one modulo $W$. It can depend on $Z$ in the discarded directions, which are annihilated by $C$.

## 5. A simultaneous kernel test

Set $r_0=64(S+d+4)^2$. On the chosen sample, either there is a compression of $R$ using one nonzero direction per pair with rank at most $3r_0$ over an extension of degree at most two, or

$$
\mathrm{rank}\left(\sum_j a_j R_j+HR+RH^\top\right)\le r_0
\tag{1}
$$

for a nonzero vector $a\in F^d$ and block-traceless $H$ over $F$. The coefficients $a_j$ here are unrelated to the exponents in $Q_j$.

Here is the verification. Write $J_{\ast}=I_m\otimes J$, $C_B=J_{\ast}^{-1} B$, and $L_{\ast}=I_m\otimes L$. For a basis of the three traceless two-by-two matrices take the three forms

$$
M_L=B L_{\ast}+L_{\ast}^\top B=J_{\ast}[C_B,L_{\ast}].
$$

If a common direction of $B$ over the algebraic closure has compression rank at most $r_0$, a direction of degree at most two suffices at rank $3r_0$. Indeed for a finite slope of degree $a\ge3$, a generically nonzero minor of maximal size $h>r_0$ has degree at most $2h$ and vanishes to order at least $h-r_0$ at the minimal polynomial. Thus $3(h-r_0)\le2h$. A rational direction works in this case. Pull the direction back by $D_0^{-\top}$. Otherwise every nonzero $M_L$ has rank greater than $r_0$ even over the algebraic closure, by restriction to an eigenline or a nilpotent chain as in [the scalar kernel test][probe].

If some nontrivial $F$-combination of the $E_j$ and three $M_L$ has rank at most $r_0$, it uses a nonpivot form. Undoing the congruence gives (1). Assume otherwise. Select $S'$ pairs of vectors, assigning $Q_j-1$ pairs to each nonpivot $j$. Require the three $M_L$ to vanish on their joint span. Require every $E_j$ to vanish between different pairs and to take the value one on each pair assigned to $j$, zero on the other pairs.

At each pair, restrict to the subspace orthogonal to the previous vectors in all these forms. Its codimension is at most $2S(d+3)$. Every nontrivial combination on that subspace has rank greater than $r_0-4S(d+3)$. For $h$ linear maps over an infinite field, if their evaluations are dependent at every vector, some nontrivial combination has rank at most $h-1$. To see this, take a point of maximum evaluation rank, change the list of maps by an invertible matrix and take first-order coefficients of the next-size minors there. A map vanishing at the point has image in the span of the independent evaluations. Apply this fact with at most $d+3$ forms. A generic first vector therefore gives independent functionals. The second vector can realize all prescribed pairings.

Keep the two $m$-columns of every selected vector jointly independent and all three commutator images of each vector jointly independent. For each fixed projective traceless $L$ the bad locus in the current affine choice space has codimension at least

$$
r_0+1-2S(d+3)-(d+3)-6S>2.
$$

The space of such $L$ has dimension two. For a fixed linear combination of the two columns the analogous codimension is at least $m-2S(d+3)-(d+3)-4S>1$. Here $m>r_0$ follows from failure of compression. These estimates work on an affine translate for the second vector. Nonempty opens have rational points over the infinite field.

The compatible pairs lie in the kernel of $B+Z\otimes J$ for some symmetric $Z$. Indeed prescribing a symmetric map on their $4S'$ independent columns imposes precisely the three $M_L$ conditions between each two chosen vectors. The alternating identity gives the fourth equation automatically. The commutator independence shows the only kernel in that head space is the prescribed $2S'$-space. The [free tail argument][probe] applies unchanged. In brief, singularity after quotienting by this kernel gives two independent tails. Differentiating in the generic symmetric tail forces one tail of shape $z\otimes l$. For head size $a=4S'$ in positions and tail size $b=m-a$, the compressed tail equation bounds the transcendence degree of $(l,\text{head},z)$ by

$$
1+(2a-2S')+b-(r_0+1-2a)<b.
$$

The uncompressed equation prescribes $Xz$ for a free symmetric tail $X$, imposing $b$ independent conditions, a contradiction. Hence the prescribed kernel can be exact.

Eliminate a nonsingular complement over the truncated algebra. The Pfaffian starts in degree at least $S'$. Its degree $S'$ term, multiplied by $C$, is a nonzero scalar times $C\prod_{j\notin I_0}u_j^{Q_j-1}=\Theta$ up to that scalar. All terms involving $W$ vanish, as do higher terms by the degree bound. This contradicts extraction of the missing element and proves the dichotomy.

As in [the finite transfer][arr], the witnesses are rational expressions in finitely many array entries, with at most one quadratic adjunction for compression. Thus the conclusion transfers on a fixed sample to sufficiently large finite instances in a contradiction sequence. For (1) the transferred direction and all blocks are rational functions of the physical variables. This is why descent in the next section can use ordinary partial derivatives.

## 6. Descending the direction to the prime field

A rational combination of the first derivatives need not be a fixed label. This step uses the graph, beyond its decorated array. Work now over the actual field $K=k(z)$, so $R_j=\delta_j R$. For $a\in K^d$ put $\delta_a=\sum_j a_j\delta_j$ and

$$
\mathcal D_{a,H}Y=\delta_aY+HY+YH^\top .
$$

Let $V_u$ be the $K$-span of all $a$ admitting a block-traceless $H$ with $\mathrm{rank}\ \mathcal D_{a,H}R\le u$. Every element of $V_u$ admits such a representation of rank at most $du$ by taking a basis among the generators. Define $u_0=r_0$ and

$$
u_{i+1}=\max(2du_i+4,\,2^{p-1}du_i).
$$

If the compression alternative fails, (1) gives $V_{u_0}\ne0$. For some $i<d$ we have $V_{u_i}=V_{u_{i+1}}=V$, by dimension. Put $u=u_i$.

First $V$ is closed under each coordinate derivative $\partial_e$. Differentiating $B_a=\mathcal D_{a,H}R$, with $\mathrm{rank}\ B_a\le du$, gives

$$
\partial_e B_a=
 \mathcal D_{\partial_e a,\partial_e H}R+
 (\mathcal D_{a,H}+\textstyle\sum_j a_j w_{ej})\partial_e R .
$$

Here the labels in the sum are the coordinates reduced modulo $p$. The derivative of a rank factorization costs at most $2du$ in rank. The other term has rank at most four because $\partial_eR$ is one exterior product of two inverse rows. This places $\partial_ea$ in $V$. In the unique reduced row echelon basis of $V$, each derivative has zero pivot coordinates. It must be zero. Hence all entries of this basis are in $K^p$, the common kernel of the coordinate derivations.

For a basis vector $a$ now all $\delta_j$ kill its entries. The $p$-fold iterate satisfies $\delta_a^p=\delta_{a^{[p]}}$ by evaluating on the generators, where $[p]$ means coordinatewise Frobenius. The connection on rows, $x\mapsto\delta_a x+xH^\top$, has $p$-fold iterate of the form $x\mapsto\delta_{a^{[p]}}x+xP^\top$ by the product rule in characteristic $p$. It preserves the position blocks. On a single-block exterior square the original action is just $\delta_a$ since $H$ is traceless. Thus each $P_i$ is traceless as well. On two-tensors the mixed terms in the $p$-th iterate vanish. Therefore

$$
\mathcal D_{a^{[p]},P}R=\mathcal D_{a,H}^{p}R,\qquad
\mathrm{rank}\ \mathcal D_{a,H}^p R\le 2^{p-1}du .
$$

So $a^{[p]}\in V$. Its pivot coordinates are identical to those of $a$, whence $a^{[p]}=a$. **The reduced basis is over $\mathbb F_p$.** No assumption that $K$ is perfect was used. We obtain a nonzero fixed direction with rank at most $du$.

## 7. Closing the contradiction

Choose constants before taking samples. Use $r=du_d$ as a safe rank bound and $c=2^{p+2}(r+1)$ in the scalar lift. Take the difference-quotient dimension $6c+4$, the corresponding $L$, and $s$ from §3. Then take $\ell,h,d_{\ast},d_1,d_2,b,m$ as in [the scalar recurrence][pins], with characteristic $p$ and this new $r$. The separation budget used to take increasingly large samples can increase along a contradiction sequence with $\lambda$ unbounded. For any fixed required sample size it is finite. No effective value for the directed-wall constant is needed.

On the chosen observations, §3 excludes every separable compression of rank at most $c$ on $s$ positions. Sections 4–6 therefore give an actual nonzero $\mathbb F_p$ direction $a$ with the requisite traceless action. Apply the scalar lift to the labelling $e\mapsto\sum_j a_j w_{ej}\pmod p$. These local rank arguments do not need that a scalar residue is missing. The group-level obstruction has already been used in §4.

Fix only the retired positions and the four batches of the lift, at a cost at most $\ell+h d_{\ast}+d_1+913d_2$. Concentration gives a surviving allowed component with more than $d_2+1$ observations and all of $A$ as its attainable set. By [the component argument](component.md) its projection under $a$ is constant. But the component generates $\Gamma$, and a nonzero linear functional on $\Gamma/p\Gamma$ is surjective. This contradiction proves the proposed implication subject to the inputs in §1.

## 8. What follows and what remains

* In dimension one with $Q_1=p^a$, the quotient test is particularly transparent. There are at most $p^a-2$ disjoint cycles of gain prime to $p$ when a class modulo $p^a$ is missing. In the truncated proof the top degree is $p^a-1$, while the final derivative still lives in characteristic $p$. No descent of multiple directions is needed.
* For $\mathbb F_p^d$ this is a statement about **joint** matching totals. Separate one-dimensional queries can all be surjective while the tuple misses a value. The coefficient extraction, rather than an intersection of separate witness lists, is the essential new proposal.
* [Subgroup reopening](reopening.md) gives a separate route from the structural implication for each smaller group to an algorithm. The polynomial degree may depend on the group. The proof does not handle characteristic two, mixed primes, or a uniform bound for integer Exact Matching. In particular, conditional statements here should not be cited as an established theorem of the PR.

[pr]: https://github.com/syoummer/deterministic-exact-matching/tree/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes
[fixed]: https://github.com/fermionoid/deterministic-exact-matching/blob/e0a1eef97b61ae8631543a5aa2d63502ed7f6248/research/fixed-group.md
[links]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/partial_links.md
[iso]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/isotropic_cut.md
[frames]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/additive_frames.md
[components]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/additive_components.md
[lift]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/additive_lift.md
[arr]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/infinitesimal_transport.md
[skew]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/skew_compact.md
[alg]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/prime-algorithm.md
[pins]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/prime-pins.md
[transport]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/skew_transport.md
[probe]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/infinitesimal_probe.md
