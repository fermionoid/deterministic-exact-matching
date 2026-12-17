# Reading the proposed prime pin proof

**Status.** This is a guide to the arguments in the archived manuscripts, principally §§358–367. The manuscripts supply proposed proofs for the inputs named in [prime-pins](prime-pins.md). Those inputs remain open for external review. The numbered reviews below are internal checks by agents working on this contribution. Some reviews concern earlier versions. In particular, read [301](archive/ultra_review_301.md) and [302](archive/ultra_review_302.md) together with [303](archive/ultra_review_303.md).

The central question is whether a missing residue modulo a prime $q$ lets us pin at most $f(q)$ edges of **any given** perfect matching $M$ so that all completions have its residue. A position means a reference edge and its two endpoints. Physical edges, including parallel copies, have separate indeterminates. A pair of parallel edges can form an alternating cycle. The proposed conclusion for $q=3$ leaves the bound of two with free choice of matching in [EM-17](../../tasks/EM-17.md) open.

## 1. Where to start

Read [the final induction](archive/prime_pin.md) first. The following table identifies where that argument delegates work. The letters match [the English formulation](prime-pins.md). Section numbers attached to a file below refer to sections within that file.

| Input | What is needed at the call site | Principal manuscripts |
| --- | --- | --- |
| B | A computable pin bound on **bipartite** multigraphs with a supplied reference matching | [Bipartite induction, §§2–4](archive/bip_prime.md) |
| S | A quotient losing $e$ dimensions, with at most one remaining row direction per position on one side, gives a separation at cost $15e$ | [Separation, §§1–2](archive/partial_links.md), [response rows, §§1–2](archive/response_lift.md) |
| A | One finite sample has all the cross-rank and difference-quotient bounds and one of two algebraic alternatives in characteristic $q$ | [Truncated array, §§1–5](archive/infinitesimal_transport.md), [kernel test](archive/infinitesimal_probe.md) |
| O | A low-rank choice of one direction per position over a finite separable extension gives odd sets with few excess neighbors | [Odd sets, §§2–5](archive/isotropic_cut.md), [reduction, §3](archive/prime_reduction.md) |
| L | One physical deletion supports the edge equations, with extra deletions controlling exceptional edges on surviving cycles | [Frames](archive/additive_frames.md), [components](archive/additive_components.md), [lifting](archive/additive_lift.md) |

For a first check of the logic, temporarily grant these five statements. Normalize the reference edge weights to zero by vertex potentials. Let $T$ be a minimum transversal of nonzero alternating cycles, and $\nu$ their packing number. Disjoint cycles flip independently. Each nonzero translation strictly enlarges a nonempty proper set when united with it in $\mathbb F_q$, so $\nu<q-1$. Induct on the bound $\nu<k$.

The key invariant is concentration. If the preceding bound is $t$ and $|T|>p+(k-1)t$, fixing at most $p$ positions leaves one allowed component with all the nonzero cycles and at least $|T|-p$ members of $T$. Otherwise either the previous induction step suffices component by component, or one component has packing number $k-1$ and its part of $T$ together with the pins is a cheaper transversal. An allowed component is a component of the union of perfect matchings in the graph currently under consideration.

Now S and concentration give a large ordered sample from $T$. Input A thins it to $F$. Input O together with B and the **previous** induction bound rules out the compression alternative of A, even on qualifying subsets of $F$. Input L treats the remaining derivative alternative. Its total cost is less than $|F|$. Pin also $T\setminus F$. Minimality leaves a nonzero cycle through at least one observation in $F$. The contradiction comes from summing edge equations on a specified earlier graph and specializing to this cycle. The [algorithm](archive/general_prime.md) is downstream of the induction.

## 2. Earlier results and the change in quantifiers

The earlier arguments explain several reused constructions. They also distinguish three forcing questions that have different hypotheses.

* **§358, uniqueness within a residue.** [Modular forcing](archive/mod_force.md) assumes $M$ is the sole matching of its residue and seeks pins leaving only $M$ among all matchings. Here $q$ disjoint alternating cycles of any gain would give a nonempty zero-sum subfamily by repeated prefix sums. [Uniform terminal ranks](archive/terminal_uniform.md) and the [finite paired array](archive/paired_bound.md) enter this proof. The path-cover algorithm is a separate application. The top-level boundary count includes the original path ends, giving $2c+4s$ for $c$ paths and $s$ pinned positions. See [review 282](archive/ultra_review_282.md).
* **§§359 and 361, compulsory edges.** Suppose every matching of the reference residue contains $S\subseteq M$. The [weighted array](archive/mandatory_array.md) keeps the graph Pfaffians as global coefficients. [Partial forcing](archive/partial_force.md) seeks a bounded subset of $M$ forcing the presence of $S$. The cycles to hit are precisely those meeting $S$. Other residues can remain. The separation lemma and the use of a bipartite graph of exits in §5 of that proof reappear below. See [284](archive/ultra_review_284.md), [286](archive/ultra_review_286.md) and [287](archive/ultra_review_287.md).
* **§360, a separate application.** [Odd shores](archive/line_shores.md) and [a bounded-treewidth union of matchings](archive/covered_backbone.md) concern a supplied spanning subgraph. The optimization guarantee is for the whole graph. An intermediate table may miss a feasible value, as [285](archive/ultra_review_285.md) explains. This branch supplies no promise on an arbitrary graph in §366.
* **§§363 and 366, a missing residue.** Many matchings may have the reference residue and they may have no common edge. Here the cycles to hit are exactly those of nonzero gain. This is where the prime order of the additive group matters. Nothing in the packing argument bounds how many disjoint zero-gain cycles may survive.

## 3. B. The bipartite proof in the archive

The [fixed-group proposal, Theorem 2](../fixed-group.md) offers a separate route to existence of B by taking the prime-order group, whose only proper subgroup is zero. For the archive's proposed **effective** bound follow [§§2–4 of the bipartite proof](archive/bip_prime.md). It uses an auxiliary odd characteristic $p\nmid q$ and a primitive $q$-th root $\omega$. The general-graph derivative proof later works in a different characteristic.

**From paths to determinants.** Contract the reference pairs. An alternative edge from the left endpoint of $i$ to the right endpoint of $j$ becomes an arc $ij$. With $T$ minimal, pinning $T\setminus(A\cup B')$ leaves transversal number exactly $2j$ for equal disjoint $j$-sets $A,B'\subset T$. If $j\ge\max(1,(k-1)t)$, a directed separator of size below $j$ would let one finish with at most $j$ more pins by induction or concentration in a strong component. Menger's theorem therefore gives $j$ disjoint paths. Use the subpaths from the last visit to $A$ before first reaching $B'$. Their interiors avoid the remaining terminals.

Let $U$ be the complement of $T$. Delete only the designated reference copies at $T$ in the matrix, retain the internal reference variables, twist each edge by $\omega^{aw_e}$, and eliminate $U$ to get the Schur complement $W^a$. The paths give a nonzero minor by a distinct matching monomial. Every internal complete matching has gain zero, so the internal determinant is independent of $a$. Restoring it shows that a missing residue $r_0$ implies

$$
\sum_a\omega^{-ar_0}\det W^a[I]=0\qquad(I\subseteq T).
$$

**From determinants to a small rank difference.** [Directed transport, §§2–6](archive/directed_transport.md) takes mixed coefficients for unordered pairs. For disjoint cycles the two oriented products on each cycle can be summed independently. Phase translation preserves the equivalence relation defined by equality of all those sums. Prime order leaves only the indiscrete or discrete relation. In the discrete case one can place distinguishing cycles on disjoint sets and multiply centered statistics to isolate one phase, contradicting the identity. The resulting path pairings allow a symmetric perturbation test. [Finite extraction](archive/directed_compact.md) is responsible for returning both independence of the square-free products on the required rectangles and a diagonal similarity, possibly after transposition, with discrepancy of rank at most $2q$. The diagonal entries can vary with edge variables. Their squares must be rational. Applying the same phase shift a second time removes a transpose at a cost of at most $4q$ in total rank because $2a\ne0$ for odd prime $q$ and $a\ne0$.

**From a rank difference to pins.** In [directed rank, §§2–4](archive/directed_rank.md), differentiating the Schur complement in one edge gives a column times a row. Project away the column and row spaces of the rank-$r$ discrepancy. Its derivative vanishes under this two-sided projection. A commutator with the diagonal logarithmic derivatives remains. Independence of square-free products rules out two large groups on which every cross difference of logarithmic derivatives is nonzero. Subtracting a scalar leaves fewer than $L$ exceptions for each edge. A single enlargement of the two quotient kernels makes the remaining commutator have even rank for every derivative. At the first arc of a path the difference of the projected outer products has rank at most one, hence vanishes. Alternating arc and internal reference-edge derivatives transfers the proportionality to the next vertex. After removing positions with vanishing factors, at cost at most $2r+10rL$ including retired positions, the phase of each surviving terminal path is the ratio of its endpoint scalars. The ratios cancel on a cycle.

For the field issue after pinning the unsampled members of $T$, see [291](archive/ultra_review_291.md). The deleted variables can still enter the diagonal similarity. Adjoining them to the constants leaves the retained physical variables independent. The other reviews cover [transport](archive/ultra_review_288.md), [the rank argument](archive/ultra_review_289.md) and [finite extraction](archive/ultra_review_290.md).

## 4. S. Separating positions after taking a quotient

The normalization in [partial links, §2](archive/partial_links.md) uses the second set of endpoints as terminals $X$ and the other vertices as $U$. The two matrices

$$
G_X=I,\qquad G_U=-K[U,U]^{-1}K[U,X],\qquad
\mathcal R[*,X]=G\mathcal R[X,X],\quad \mathcal R=-K^{-1}
$$

describe the same row relations up to an invertible right factor. The needed statements are [terminal rank, §1](archive/terminal_rank.md) and [response lifting, §§1–2](archive/response_lift.md). Although the latter starts over complex rational functions, the intended use here is in odd characteristic. The proof uses independent edge variables, formal derivatives and linear algebra, including the odd order of a skew block with a one-dimensional kernel.

There are three distinct costs.

1. A family of original rows of rank at most $e$ can be made zero by at most $e$ deletions. Give each row a private terminal and apply the rank separator to the resulting cross block. The separator count subtracts one reserved exit for each odd block forced by the kernel support.
2. Apply this once to the zero projections modulo an $e$-dimensional space. For these fixed deletions, take relations that hold in the quotient yet fail on the recomputed response. When their projected support spaces form a direct sum, the asserted count is $13e$. In §2 of the response proof the relation columns have deficiency at most $e$. Removing dependent batches of size at most seven costs at most $7e$. The surviving local representations use at most three indices per internal vertex. The two ends of each deleted internal pair then cost at most $6e$ more. Check the identity obtained by differentiating **before** projecting, since the coefficients may depend on the same edge variables.
3. For projected pairs of rank at most one still independent after this operation, choose a maximal independent set of their projected lines. The original rows of all such pairs have rank at most $13e+e$. A separate rank separation costs at most $14e$. The other pairs are already separated by the inverse-entry derivative test in [the algebra review](algebra-review.md). Completing a deleted terminal to its reference pair only removes terminal columns. The union costs at most $15e$.

Thus a maximal selection of $j$ independent whole pairs gives a $30j$ separator by quotienting by its $2j$ rows. This is the input to the ordered Ramsey sample in [prime reduction, §2](archive/prime_reduction.md). At this stage only **separated** equal-size sets have the required lower bound $2j-2$. The stronger statement for interleaved sets comes from A.

## 5. A. The finite array in characteristic $q$

There are two versions of the paired argument. The phase version in §364 gives a discrepancy after a positionwise determinant-one congruence, or a compression by one direction per position. See [the symplectic test](archive/symplectic_probe.md), [paired transport](archive/skew_transport.md), [finite extraction](archive/skew_compact.md) and internal reviews [292](archive/ultra_review_292.md), [293](archive/ultra_review_293.md) and [294](archive/ultra_review_294.md). Arbitrary two-by-two changes of basis give no immediate analogue of the scalar cancellation along paths in B. The version actually used for L is [§365's truncated array](archive/infinitesimal_transport.md). It reuses substantial parts of the earlier proofs.

### 5.1 Obtaining local freedom on a pair

For odd prime $q$ put $\epsilon^q=0$ in characteristic $q$, replace each variable by $(1+\epsilon)^{w_e}z_e$, and denote the Pfaffian and negative inverse by $P(\epsilon)$ and $\mathcal R(\epsilon)$. The functional $\Lambda$ selects the missing power in the basis $(1+\epsilon)^i$, $0\le i<q$. For every set of whole positions, including the empty set, the complementary Pfaffian identity gives

$$
\Lambda\big(P(\epsilon)\operatorname{Pf}\mathcal R(\epsilon)[I]\big)=0.
$$

All coefficients have numerator and denominator degree at most $q$ in **each** original variable, by $P(\epsilon)^q=P(0)^q$. For order zero one needs the stronger common multiaffine denominator, multiaffine numerators and rank-two bound for a single-variable change.

The first difficult inference is from these algebraic constraints to independent linear operations on different position pairs. The following is a reading order for that inference.

1. [Paired bound, §2](archive/paired_bound.md) and [global coefficients, §1](archive/mandatory_array.md) use Ramsey extraction and an ultraproduct to get an order-homogeneous array indexed by the rationals. For a fixed finite tuple, preservation of the full relation ideal needs a uniform degree argument. After moving a relative transcendence basis of the original variables into the coefficient field, $v$ coordinates in $a$ remaining variables with per-variable bound $u$ give the cleared degree bound $uvaD$ for products of degree $D$. If the transcendence degree drops, counting monomials gives a bounded-degree relation. The finite subfield defining each relation space allows a relation to recur. In the truncated version keep **all** coefficients together, including the global ones.
2. For each unordered pair $ij$ remove just its cross-block data from the field of coefficients. On the table of $1$, entries and pairwise products, take linear functionals killing $1$. See [paired rational extraction, §§2 and 4–6](archive/paired_rational.md). The required local property concerns the constant terms of the resulting two-by-two blocks. Their span for any single pair is nonzero. The combined column directions at $i$ for any two different partners on the same side of $i$ span dimension two. Failure would leave a common direction or zero variations. On two separated intervals this would recover a nonzero row combination of each block by a single rational expression in shared, row and column parameters.
3. [Paired bound, §§3–5](archive/paired_bound.md) excludes that rational expression. If no pole dominates both parameter factors, the rank on a $j$ by $j$ rectangle is at most $j+O(1)$, contradicting $2j-2$. In the mixed-pole case the proof moves an original variable that changes a projective coordinate of a finite row frame. The rank-two change is a new scalar times a matrix over the old field. The argument must retain the exceptional rows even when the projecting row direction changes there. [Moving poles, §§3–5](archive/moving_poles.md) would force the new coordinate into the old field.
4. The last step depends on [the common-parameter argument](archive/moving_abelian.md) with [its positive-characteristic replacement](archive/positive_abelian.md). Check in particular the uniform genus bound for a curve trivializing prime-to-characteristic torsion, the Kummer and Lang–Néron rank bounds, and the use of isogenies under successive variable replacements. A bound on the number of punctures alone would be insufficient in wild characteristic. The divisor argument in §4 supplies a multiple of the mixed polar divisor for the projective-frame calculation. These are genuine geometric dependencies of the proposed extraction.

The local property gives full rank from a fixed row set to a sufficiently large unused interval. Otherwise a maximal set of columns describes a row relation. Apply the pair operations at two fresh columns on the same side of a row with nonzero coefficient. That coefficient would annihilate both sets of column directions. [Finite extraction, §3](archive/skew_compact.md) uses this also for interleaved sets and for the rank exclusion

$$
\operatorname{rank}[(s_i-t_j)l_i^\top R[i,j]]_{i\in A,\ j\in B'}>d
$$

on disjoint $L$-sets whenever every $l_i\ne0$ and every cross difference is nonzero. In each cell take a basis from $1$ and the four entries, of size between two and five. Their cellwise products are independent over the common exterior field. A rank-$d$ factorization would allow eliminating one basis element in at least $L^2-2L$ cells. Each row has at most one exceptional partner on either side. Clearing the coefficients simultaneously gives a spanning set of relative size at most

$$
(4/5)^{L^2-2L}\binom{2L^2+w_0}{w_0},\qquad w_0=(3d+4)L .
$$

This explains the strict inequality used to choose $L$. It is important that the factorization parameters can themselves depend on the array.

### 5.2 From mixed coefficients to the kernel test

Follow [truncated transport, §§3–4](archive/infinitesimal_transport.md) together with [paired transport, §§2–4](archive/skew_transport.md). With $J$ the standard skew two-by-two matrix, multiply the selected blocks $X_{ij}(\epsilon)$ on the right by $J$ to get transfers. Reversing an edge takes the adjugate. On a simple cycle of length at least three the mixed Pfaffian coefficient is a signed trace of the product. For disjoint cycles every subset of traces satisfies the corresponding product identity with $P$ and $\Lambda$. If one trace has nonzero linear coefficient, take $q-1$ disjoint order copies and subtract each trace's own constant term. The remaining product starts at degree $q-1$. This contradicts $\Lambda(\epsilon^{q-1})=1$.

Path combinations are linear over the coefficient field, with the same combination used for the whole truncated series. With fixed endpoints one can move the interiors of a basis of paths off a finite forbidden set. Pairing two such representations by the trace against the adjugate shows that their determinant has zero linear coefficient. For each observed position $i$ take a transfer combination $D_i(\epsilon)$ to one common extra position with invertible constant part $d_i$. Two rank-one paths with independent end directions suffice when no single invertible path is available.

Using separately indexed paths for repeated off-diagonal variables simulates symmetric perturbations. The diagonal term uses deletion of a whole pair, so it contributes a **constant** multiple of $J$. The correction is $Z_{ii}(\det d_i-\det D_i(\epsilon))J$, of order at least two. After changing frame the matrix has the form

$$
B+Z\otimes J+\epsilon E+O(\epsilon^2),\qquad Z=Z^\top ,
$$

and the external factor is a unit. A constant-term kernel of dimension exactly $2(q-1)$ with nondegenerate restriction of $E$ would give a first Pfaffian term of degree precisely $q-1$. Eliminate a nonsingular complement to see this. Again the functional forbids it.

The converse implication is the purpose of [infinitesimal probe, §§2–4](archive/infinitesimal_probe.md). For $s=q-1$ and $r=64(s+1)$ the proposed alternatives are a common two-column compression of rank at most $3r$ over an extension of degree at most two, or a rank-$r$ discrepancy after a traceless action over the base field. Three checks are particularly useful.

* A minor of a quadratic pencil of generic rank $h>r$ that drops to rank at most $r$ at a parameter of degree at least three is divisible by the minimal polynomial to power at least $h-r$ when the minor has size $h$. Thus $3(h-r)\le2h$. The argument counts multiplicity in a local ring and works even for an inseparable parameter.
* Write $C=(I\otimes J)^{-1}B$. When a proposed kernel vector is represented by two columns $x,y$, a symmetric $Z$ must map them to the corresponding columns of $-Cv$. For two such vectors the independent cross conditions come from the three forms $B(I\otimes L)+(I\otimes L)^\top B$ with $L$ traceless. The proof constructs $s$ pairs orthogonal for these forms and paired nondegenerately for $E$. It has to preserve independence of both the ordinary columns and the commutator images at each choice.
* The prescribed kernel must be **exactly** the whole kernel. The free symmetric tail is treated after quotienting out the prescribed kernel. Persistent singularity would give a decomposable tail $z\otimes l$. Compression by $l$ bounds its parameters, while specifying the image of $z$ under the free symmetric tail imposes more independent conditions than that bound allows. See also [the earlier tail argument, §3](archive/symplectic_probe.md).

Undoing the frame gives either per-position nonzero $h_i$ over one quadratic extension or a traceless block diagonal $H$ over the rational function field with $\operatorname{rank}(\delta R+HR+RH^\top)\le64q$. Here $\delta=\sum_e w_ez_e\partial_{z_e}$.

### 5.3 What makes the proposed threshold effective

[Truncated transport, §5](archive/infinitesimal_transport.md) strengthens the finite conclusion by seeking rational templates in all data of degree at most the array size $n$. The compression branch may use one root of a common monic quadratic with such coefficients. An infinite-array witness uses finitely many data and fixed degree, so it should give these bounded templates in sufficiently large members of the sequence. The other rank assertions must hold on the **same** selected positions.

For decidability at each fixed $n$, eliminate the algebraic unknowns with template coefficients still formal. Retain a high enough degree of the data relation space to preserve every specialization of those coefficients. [Directed extraction, §4](archive/directed_compact.md) describes reducing the number of original variables by specializing a relative transcendence basis. The remaining search uses finite relation spaces and quantifier elimination over algebraically closed fields. The hereditary input conditions let the first size with no counterexample serve as a threshold. See [297](archive/ultra_review_297.md) and [298](archive/ultra_review_298.md). A compactness argument alone would give no search procedure for the proposed bound.

## 6. O. Turning one direction per pair into odd sets

[Odd sets, §§2–3](archive/isotropic_cut.md) uses formal differentiation of the compression $Y=H^\top\mathcal R H$, where **in this manuscript** $H$ is the matrix of disjointly supported columns $h_i$. Take $b_i$ with $\det[h_i,b_i]=1$, put $G=\mathcal R H$, and let $\rho_i=b_i^\top G[i,*]$. Write $\partial_e h_i=\alpha_i h_i+\beta_i b_i$. Extension of the edge derivations requires separability. A common quadratic extension in odd characteristic suffices.

Quotienting on both sides by the row space of $Y$ kills its differentiated rank factorization. The remaining coefficient term is $\sum_i\beta_i e_i\wedge\rho_i$, of original rank at most $2c+2$ for $\operatorname{rank}Y\le c$. The difference-quotient bound of A forces each $\beta$ to have fewer than $L$ zeros or fewer than $L$ nonzeros. If a dense one exists, add its coefficient matrix's rows to the quotient kernel. Comparing every other derivative to that same dense vector, via the ratios of their coefficients, reduces each support to fewer than $2L$ positions in the quotient.

Retire small dependent batches of the pairs $(e_i,\rho_i)$. The interleaved cross-rank bound implies a loss of at most $2+c$ dimensions before taking the first quotient. Accounting for that quotient gives at most $a_0=4c+4$ retirements of batches, at most $2La_0$ positions removed and total dimension loss at most $D=3c+2+4La_0$. For each edge the projected exterior product of its endpoint rows now has rank at most two, while the coefficient expression has rank twice the number of its surviving terms. Thus the rows are dependent or span a single plane $\langle e_i,\rho_i\rangle$.

Two graph steps in [§§4–5](archive/isotropic_cut.md) are essential.

* Take components $J$ of the graph induced by the nonzero projected rows. The plane description propagates through adjacent nonzero rows. Each component touches at most one live observation. To show oddness, obtain full support of the kernel of $K[J,J]$. When both ends of a live pair lie in $J$, differentiation in its reference variable supplies the extra kernel vector needed for the support argument. For a full-support kernel vector $x$ and another kernel vector $y$, differentiating $x^\top K[J,J]y=0$ implies $x_u y_v=x_v y_u$ on every internal edge. Connectivity gives nullity one and skew symmetry gives odd order.
* Let $Z$ be the exterior neighborhood. Use one internal kernel column per component to form the exit columns $K[Z,J]r_J$. In equation (4) the matrix $W$ accounts for lifting across the quotient kernel. Differentiate in an exit variable, then project away the exit columns and $W$ on one side and the quotient kernel on the other. The surviving tensor is a coordinate column of $Z$ times a nonzero interior row. Thus all coordinate columns belong to the eliminated span. This is the source of $|Z|\le\#\{J\}+D$.

[Prime reduction, §3](archive/prime_reduction.md) reserves one reference exit per odd set and pins the reference pairs meeting the excess neighbors. This leaves exactly one exit per odd set in any completion. An option in the auxiliary bipartite graph records the exit **and** an internal matching. Only the reference completion is kept at the reference exit. Apply B, then handle possible internal changes at unchanged exits separately by the packing induction. If one internal graph consumes the whole packing budget, it contains at most one live position, contradicting the concentration forced by minimality. The exact inequality is $s-2La_0-1>D+B$ in [prime-pins, §5](prime-pins.md).

The large-characteristic choice in the phase version lets one seek separable witnesses for general algebraic systems. In characteristic $q$ the argument uses only the exclusion of witnesses **already in finite separable extensions**. See [295](archive/ultra_review_295.md) and [296](archive/ultra_review_296.md).

## 7. L. A common quotient, local equations and four deletion batches

### 7.1 Why the quotient is common to all edges

Restore $H$ to its meaning in the derivative branch of A. In [frames, §2](archive/additive_frames.md), a traceless block diagonal matrix $T$ with $\operatorname{rank}(TR+RT^\top)\le c$ has fewer than $\ell=s+L$ nonzero blocks. Squaring the action uses $T_i^2=-(\det T_i)I$ and the difference-quotient exclusion to force a common determinant outside fewer than $L$ positions. A common nonzero determinant yields a common eigenvalue in a quadratic extension. A nonzero nilpotent block has a length-two Jordan chain. Either case on $s$ positions would supply a compression excluded by O.

Set $\nabla x=\delta x+xH^\top$, $\mathcal D Y=\delta Y+HY+YH^\top$ and $B_1=\mathcal D R$. Since $\delta^q=\delta$, the operator $\nabla^q-\nabla$ is linear with traceless blocks $P_i^\top$. Apply the support estimate to $P$ using $PR+RP^\top=\mathcal D^{q-1}B_1-B_1$. Apply it separately to each $\partial_e H$ via the edge derivative of $B_1$. The latter supports can vary with $e$.

The initial kernel in [frames, §3](archive/additive_frames.md) contains the rows of $B_1$ and their first $q-1$ iterates under $\nabla$, together with the four-row spaces $Q_i$ at positions in the support of $P$. This makes the kernel invariant. Repeatedly absorb small dependent batches of $Q_i$. Independence of the original rows up to budget $b$ bounds the cost by $d_1$ dimensions and $\ell+h d_*$ retired positions. The resulting quotient has $\nabla^q=\nabla$. Each edge error

$$
\Delta_{uv}=(\nabla g_u)\wedge g_v+g_u\wedge(\nabla g_v)+w_{uv}g_u\wedge g_v
$$

has rank at most four. The differentiated identity puts it in a direct sum of the special exterior spaces of the few live blocks supporting $\partial_eH$. Each nonzero summand has rank at least two. Thus at most two blocks occur on the edge.

### 7.2 Local forms that the lift must preserve

Write $U_i$ for the two coordinate rows, $V_i=JR_i$ for the rotated two response rows, $Q_i=\langle U_i,V_i\rangle$, and $S_i(a)=\langle a^\top U_i,a^\top V_i\rangle$. The special exterior space is spanned by $(a^\top U_i)\wedge(a^\top V_i)$. [Local components, §§1–3](archive/additive_components.md) classifies components induced by vertices with $\dim\langle g_v,\nabla g_v\rangle=2$. The following alternatives describe the component and its nonzero neighbors. They may overlap.

| Case in the manuscript | Space containing all relevant rows and derivatives | Extra rows tested for the lift |
| --- | --- | --- |
| First | One plane, with all errors zero | None |
| Second | A single $Q_i$, required for a component containing a live observation endpoint | Both physical and both artificial rows at $i$ |
| Third | $S_i(a)+\langle x\rangle$ with $x\notin Q_i$ | Both artificial rows at $i$ |
| Fourth | $S_i(a)+S_j(b)$ for distinct positions | Both pairs of rows at each of $i,j$ |

The test dimensions are at most $2,4,5,8$. In [lifting, §§2–4](archive/additive_lift.md) attach an artificial terminal to each observed endpoint and translate the corresponding physical reference variable by an independent $\lambda_i$ on live positions. After a common invertible column change the artificial pair has rows $E_i(\lambda)=U_i-\lambda_i V_i$. This is crucial in the third case. If both directions of $S_i(a)$ already have physical expressions, compare the two coefficients of $\lambda_i$ **after** transferring the concrete relation and undoing the target column factor. Setting $\lambda_i=0$ at the outset would give just one of them.

### 7.3 Which graph each deletion controls

The four applications are made from the original response construction. A row relation valid after one deletion need not stay valid after a union of deletions.

| Batch | Bound | What is used later |
| --- | --- | --- |
| First | $d_1$ | The physical part defines $G^\circ$ and its negative inverse for the final sum. Observations losing artificial terminals also count against the budget. |
| Second | $d_2=981d_1$ | Its physical part alone defines the allowed components used to exclude exceptional edges with a successful second lift. |
| Third | $d_3=57d_2$ | After zeroing rows for the enlarged kernel, collect unresolved exceptional edges on cycles with one fully surviving observation. |
| Fourth | $14d_3$ | Simultaneously zero both rows of every edge collected at the preceding step. |

For the first lift, a maximal direct sum of failed test families has dimension at most $8\cdot13d_1$. Add the lost observation blocks and the old kernel for a bound $109d_1$. Absorbing blocks that have lost rank or pairs that have acquired an intersection gives $9\cdot109d_1=d_2$. At this stage surviving blocks are pairwise disjoint in the quotient. Joint independence of the entire surviving family is unnecessary.

For the second lift, at most $14d_2$ four-dimensional blocks can fail. Otherwise, among $14d_2+1$ tested blocks, the dimension loss allows greedily selecting more than $13d_2$ failed families in direct sum. In a successfully lifted block of type (5) in [lifting, §5](archive/additive_lift.md), the rows of an exceptional edge become dependent when restricted to any other fully surviving observation's two columns. The inverse-entry derivative test rules out having such an observation in the same allowed component as the edge, if the edge is allowed. Thus at most $d_2+1$ observations lie there. Adding the failed blocks to the kernel gives $d_3$.

**The correction matters at exactly one observation.** [Review 301](archive/ultra_review_301.md) showed why cutting out one observed matching edge and adding two artificial terminal edges can produce consecutive nonmatching edges. The eight-vertex example and a derivative computation are in [the algebra review](algebra-review.md). Many observations in a component do not imply two on a particular cycle.

In the revised proof the two rows of **every** edge of the cycle are independent on the unprojected columns of its one surviving observation, by the nonzero mixed derivative of the component Pfaffian logarithm. For an unresolved edge surviving the third deletion, both original projections modulo the enlarged kernel must therefore be nonzero. They lie on one line and their relation fails on the third response. A maximal independent family has at most $13d_3$ lines, so the **combined original rank** of all these endpoint rows is at most $14d_3$. The fourth deletion uses just this total rank. Replace artificial deletions in the last two batches by fixing the incident reference pairs. Any surviving cycle of the indicated kind would survive each batch individually, contradicting row independence after the fourth. The further cost is $d_2+15d_3=856d_2\le913d_2$. See [299](archive/ultra_review_299.md), [300](archive/ultra_review_300.md) and the [recheck of the corrected passage](archive/ultra_review_303.md).

### 7.4 The final specialization

[Prime pinning, §§4–5](archive/prime_pin.md) uses concentration after the second physical deletion to place the surviving nonzero cycle in a component with at least $m-d_2>d_2+1$ observations. It therefore avoids all exceptional edges. Return to the **first** physical deletion for the summation. The source relation is $y[o]=-H_o Z[o]$ for the two inverse columns $Z$ at the source. Tracelessness makes the boundary term vanish.

Cancel nonexceptional terms identically before scaling all variables outside the cycle and $M$ by $\eta$. Only exceptional endpoints need regularity at zero. At a one-dimensional point $\nabla g_v=a_vg_v$, the recurrence $f_0=1$, $f_{j+1}=\delta f_j+a_v f_j$ gives $f_q=a_v$. A negative valuation for $a_v$ would force valuation $q$ times as negative for $f_q$, since $\delta$ does not decrease the order in $\eta$. Thus the remaining terms vanish at zero. The derivative of the source inverse entry is a nonzero multiple of the cycle gain. [Review 302](archive/ultra_review_302.md) checks the sign and specialization and explicitly records its dependence on the correction in 303.

## 8. Two routes from pins to witnesses

[The English algorithm, §§1–4](prime-algorithm.md) uses the finite-group interface in [holes, Theorem 1](../holes.md) and describes an increasing budget following [fixed-group, §8.2](../fixed-group.md). The archived [general prime algorithm](archive/general_prime.md) gives another route.

* **Parity.** [Actual matching generators](archive/matching_rows.md) give an integer generating family of matching vectors. On a nonempty graph the degree equation at any vertex makes the coefficients for another matching sum to one. Thus a single parity on that family implies a single parity overall.
* **Odd primes.** For the difference lattice $L$ and its saturation $\Lambda$, $2\Lambda\subseteq L\subseteq\Lambda$ suffices. Invertibility of two permits the saturated-basis test and an edgewise congruent integer lift whose complete matching cost is constant. The Petersen example in [the English algorithm, §5](prime-algorithm.md) shows why the parity branch is separate.
* **Reopening.** Once the endpoints $S$ of a certificate have been found, release them. Enumerate the outside vertices $D$ matched into $S$, prohibit edges internal to $D$ in the boundary matching, and query $H-D$ for $H=G-S$. Originally unusable edges of $H$ can matter. A successful constancy test puts no upper bound on the number of original residues.
* **Deletion recursion.** Read [§§38.1–38.8](archive/sections/038.md) with [review 304](archive/ultra_review_304.md). The archived state associates each prescribed edge injectively with a deleted neighbor of an endpoint. When a free proxy entrance can change, the entire corresponding strong component of the bipartite quotient must be rematched. Its corrected contribution replaces the proxy cost. Treating the result as a table for the initially chosen entrance can introduce impossible values. The bicritical recursion preserves the identity of virtual edges and accounts for forbidden edges in the deletion budget. The decomposition tree is fixed across queries.
* **Bit costs.** With the boundary state fixed, union, sumset and constant translation commute with reduction modulo $q$. This is why the archived algorithm can avoid an integer interval of width proportional to binary-encoded weights. The lift certifies constant integer costs on the complete graph. Its numerical magnitude must not enter the enumeration bound. Recover witnesses by trying physical edge deletions with exact set calls, starting separately from the original graph for each target.

The proposed bit bound is $g(q)(P+2)^{O(1+f(q))}$ for explicit input length $P$. Its exponent depends on the prime. On $q-2$ disjoint four-cycles each offering weights zero and one, a residue is missing and every cycle needs a pin. Increasing the prime to distinguish all integer counts therefore gives no uniform polynomial bound by this enumeration. The [finite checks](checks.md) concern specified examples and local identities. The geometry, effective extraction, common lift and full induction require proof review in their own right.
