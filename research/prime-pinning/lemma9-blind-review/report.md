# Independent referee report on Lemma 9, Section comparison

## Verdict and scope

**I find the lemma correct and its use in the exceptional-row argument valid.** I found no counterexample under the supplied hypotheses and no missing mathematical step requiring a new hypothesis. I recommend a short clarification of the domains and of what “vanish identically” means in positive characteristic. One stronger assertion about arbitrary restrictions of domains would be false. An example is given below.

References use the line numbers in the three supplied excerpts. I verified the implication from the record-space, divisor and tensor setup in 01 to the lemma in 02 and its use in 03. I take the earlier construction of those data as input. This report does not certify the earlier bounded-degree, alteration, ultraproduct or matrix arguments, or any result outside these excerpts.

## Precise formulation

Write \(k=F_b\), \(k'=F_b'\), with \(k\subset K\subset E\) and \(k'\subset E\) algebraically closed as in 01, lines 165 and 190. Calculations with points and ranks can be made in a further common algebraically closed field. Let \(X,Y\) denote the original row and column opens, and abbreviate their columns of functions by \(P,Q_y,A_x,B_y\). The projective closure \(Q\) of the image of \([Q_y]\) is irreducible, nondegenerate and positive dimensional. These facts follow from minimality and \(d_0\ge 2\) in 01, lines 157–161. Primes denote the transported construction.

The old record spaces \(X_0,Y_0\) have dominant projections to \(X,Y\) over \(K\). Use common dense opens over \(K\) for the record maps and all old functions in the separated expressions. The columns \(A,B\) are allowed coefficients in \(E\), since they are linear combinations of finitely many old functions over \(K\) (01, lines 190 and 200–206). Put
\[
 U=J_0^{-1}A,\qquad V=J_0^tB,\qquad T=H^{-t}.
\]
On the respective common covers we are given
\[
 P'_x=\lambda HP,\qquad A'_x=\lambda U,\qquad
 Q'_y=\mu TQ_y,\qquad B'_y=\mu V,
\]
as rational identities with nonzero rational factors. The map \(T\) identifies \(Q_E\) with \(Q'_E\). On the product of old records,
\[
 U^tV=A^tB=\sum_{j=0}^e {e\choose j}N_j C^{e-j}.
\]
Here \(N_0=D=P^tQ_y\), all \(N_j\) for \(j<e\) vanish wherever \(D=0\) on the given opens, and \(N_e=A_x^t B_y\).

For \(w\in Q\) generic over \(K\) such that \(w'=Tw\) is generic over \(k'\), take \(L_0,R_0\) to be the spans of \(U,V\) on \(P^tw=0,[Q_y]=w\) respectively. Use all geometric branches, with ordinary vector-space spans of field-valued points. Then
\[
 L_0\subseteq L'(w'),\qquad R_0\subseteq R'(w'),\qquad
 \operatorname{rank}(L_0\times R_0\to\Omega)=\rho,
\]
where \(\Omega\) is the common field and \(\rho\) is the generic rank of the dot pairing in 01, lines 212–225. In particular neither parameter is assumed generic over \(E\).

## Check of the author's proof

### Geometric membership in characteristic p

**02, line 3 is valid.** Over \(M=k'(Q')\) work first in \(\overline M\). The automorphisms over \(M\) permute all the geometric points used for the span, so they preserve that subspace. Uniqueness of reduced row echelon form fixes its entries. An algebraic element fixed by every such automorphism has only one distinct conjugate, hence is purely inseparable over \(M\). Applying this to the finitely many coefficients of equations for the span, a common \(p^a\)-power makes all coefficients rational over \(M\). For instance an equation becomes
\[
 \sum_i c_i^{p^a} z_i^{p^a}=0.
\]
This is equivalent on field-valued points to the original equation by injectivity of Frobenius. On an affine parameter chart one clears the finitely many denominators, keeping their nonvanishing locus.

Every parameter generic over \(k'\) gives an embedding of \(M\) that extends to its algebraic closure. The span commutes with further algebraically closed field extension. Indeed, a linear form vanishing on the geometric values vanishes on the reduced geometric fibre by density of closed points, and therefore still vanishes on all field-valued points after extension. The old spanning values also remain available. This handles nonreduced fibres without any separability or generic smoothness assumption.

### Why the specialization works

**02, line 5 is valid.** On the product of a row open and \(Q\), the incidence cuts out a nonzero hypersurface. Each irreducible component of its support has codimension one. If a component failed to dominate the row open it would be a product of a row divisor with all of \(Q\), by dimension and irreducibility. This contradicts base-point freeness of \(P\) and nondegeneracy of \(Q\). Failure to dominate \(Q\) would give the entire row open times a parameter divisor, contradicting linear independence of the entries of \(P\). These arguments persist under dominant pullback of the row functions to the record space and scalar extension. The column graph dominates the parameter variety by definition.

At the generic point over \(E\) of **each** record incidence component, the record is generic over \(E\). One can lift it, after field extension, into the dense open of the corresponding common cover where all identities hold and the scalar factor is nonzero. This uses dominance and the nonempty generic fibre of that open. The parameter is generic over \(E\) as well, and its transform is generic in \(Q'_E\). The four cover identities now give the primed memberships. The cleared tests pulled back along \(T\) and the record functions vanish on every reduced component, so on their common domain they vanish at every point of the specified section. The remaining parameter denominators are nonzero by genericity of \(w'\) over \(k'\).

This argument avoids a potentially serious mistake. The cover need not admit a good lift at the specified section, which can be exceptional over \(E\). Only generic lifts entered the polynomial identities.

### Rank on the old section

**02, line 8 is valid.** The product identity above is an identity of regular functions on the selected opens. At an old row and column in the two sections, \(D=0\), hence
\[
 U(x,u)^tV(y,v)=N_e(x,y)=A_x(x)^tB_y(y).
\]
There is no evaluation of \(f\) at a pole. The surviving binomial coefficient is one even if \(p\mid e\).

A geometric generic point of each original row fibre component at \(w\) has generic row coordinate over \(K\). To see this, put \(d=\dim X\) and \(q=\dim Q\). The fibre is cut out by a nonzero equation on the row open. Each nonempty component has dimension \(d-1\), so the pair has transcendence degree \(d+q-1\) over \(K\). It is generic on an incidence component, which dominates the row space. The column version follows from the graph, with generic fibre dimension \(\dim Y-q\). Consequently every such branch meets the image of the required old record open densely, since that image contains a dense open over \(K\). This is where genericity over \(K\) matters.

The liftable values thus span the original spaces on both sides. Choose a nonzero minor of size \(\rho\) using those values, extending fields if needed. The same minor on the lifted records is unchanged entry by entry. This gives the lower bound, with the zero-rank case immediate. The two inclusions give the upper bound because the full primed rank at \(w'\) is \(\rho\). The argument allows both restricted spaces to be proper subspaces of their primed counterparts.

## Independent check of the inclusions

There is also a direct proof using projective images, as recorded before viewing the author's proof. Let \(Z'\) be the closure of the image of \(([P'_x],[A'_x])\) in the product of the two projective spaces over \(k'\). The cover identities and dominance imply that \(([HP],[U])\) lands in \(Z'_E\) wherever defined, since the inverse image of a closed set is closed. Zero values of \(U\) already satisfy membership.

The actual primed image contains a dense open \(W\) of \(Z'\) over \(k'\) by constructibility. No irreducible component of \(Z'\setminus W\) can be wholly contained in the hyperplane on the first coordinate defined by \(w'\). Indeed a single \(k'\)-point in the component gives a nonzero vector representing its first projective coordinate, and generic \(w'\) in nondegenerate \(Q'\) cannot annihilate that coordinate. The same holds for \(Z'\) itself. Every component of the full hyperplane section has codimension one in \(Z'\). Its intersection with the boundary \(Z'\setminus W\) has codimension at least two in \(Z'\). Hence the actual image meets every section component densely. Closedness of the projective linear span proves the first inclusion.

For columns use the closure of \(([Q'_y],[B'_y])\) and the projection to \(Q'\). The dense image open remains dense on the generic fibre and after scalar extension. For example, each proper boundary component either misses the generic fibre or has strictly smaller generic fibre dimension. The same closedness argument proves the second inclusion. This proof gives an alternative to the Frobenius tests, including in the inseparable case.

## Check of the application

**03, line 3.** The moving-divisor claim is sound. Normalize \(Q\) over \(K\) and extend scalars to \(E\). Normality persists here since \(K\) is algebraically closed. The finite birational map sends every prime divisor above the hyperplane section to a divisor below. If every component below were defined over \(K\), all prime components above would also be defined over \(K\), as components of the inverse images of those fixed divisors. Irreducible varieties over an algebraically closed field remain irreducible under extension. The integer multiplicities upstairs are then fixed as well. For any automorphism of \(E/K\), the ratio of the transformed section to the original has divisor zero on the normal projective variety, hence is a scalar. Independence of the coordinate sections forces \([\xi]\) to be fixed. The fixed field is \(K\), since any element outside \(K\) can be included in a transcendence basis and moved by translation, extending the automorphism to the algebraic closure. This gives the claimed contradiction.

**03, line 5.** The generic point of a moving prime divisor of \(Q_E\) is generic over \(K\). Otherwise it would lie in a proper closed set over \(K\) and be generic on one of its divisorial components, all defined over \(K\). For the other field, \(w'=Tw\) is generic over \(E\) on a hyperplane component of dimension \(q-1\). Since the hyperplane equation is already defined over \(k'(x'_i)\), its transcendence degree over that field is at most \(q-1\), and is at least \(q-1\) by the computation over \(E\). Thus
\[
 \operatorname{trdeg}_{k'} k'(x'_i,w')=d+q-1.
\]
The pair is generic on a primed incidence component, and two-sided dominance gives genericity of \(w'\) over \(k'\). This verifies both parameter hypotheses of Lemma 9, also when \(q=1\).

**03, lines 7–12.** The special identity is a rational identity on the column cover with the indicated row fixed. The row \(x'_i\) is generic over \(k'\), so the primed row functions used here are defined. Substitute \(B'_y=\mu V\) and \(Q'_y=\mu T Q_y\) into \(N'_e=D'(f')^e\) there, use \(f'=g_i(v)\), and cancel \(\mu\) in the function field. Dominance gives
\[
 A'_x(x'_i)^tV=\xi^t Q_y\,g_i(v)^e
\]
on the old column record space. Both sides are regular on the specified old open, since \(g_i\) is linear in the records over \(E\) (01, lines 181–186). Its right side vanishes on the whole old fibre. No value of \(\mu\) at this fibre has been used.

For the linear algebra, let \(h:R'(w')\to L'(w')^*\) be the dot pairing map. Lemma 9 gives
\[
 \rho=\operatorname{rank}\big(R_0\longrightarrow L_0^*\big)
 \le \dim h(R_0)\le \dim h(R'(w'))=\rho.
\]
Thus \(h(R_0)=h(R'(w'))\). Since \(A'_x(x'_i)\) lies in \(L'(w')\), annihilation of \(R_0\) implies annihilation of \(R'(w')\). This is exactly the quotient-by-the-radical statement in the manuscript.

**03, lines 14–16.** Choose \(y'\) generic on a geometric fibre component over \(w'\), with genericity taken over an algebraic closure of \(k'(x'_i,w')\). It adds \(\dim Y-q\) to the transcendence degree. Because \(w'\) is recovered from \(y'\), the pair \((x'_i,y')\) has transcendence degree \(d+\dim Y-1\) over \(k'\). The column is generic over \(k'\) by the column graph, and the row was already generic. This identifies a mixed divisor component on which \(D'=0\). The mixed divisor identity gives order zero for \(N'_e\) there (01, lines 150–161), hence its generic value is nonzero. This contradicts the annihilation just proved. Finally a single common projective change preserves the ordered frame ratio. A frame and extra point all defined over \(K\) would give the transformed ratio in \(K\), contrary to 01, lines 169–174.

## Recommended local edits and a boundary example

1. **Clarify the domains in 01, lines 219–225.** Add “On the old record spaces take common dense opens over \(K\) on which the projections, records and the finitely many old functions used in the separated expressions are regular and the indicated original opens are respected. Form the geometric spans after extending scalars.” This is available from 01, lines 190 and 204, and is already used in 02, line 8. I classify the omission in the display as expository.
2. **Clarify reduced supports in 02, line 5.** Say “vanish on the reductions of the incidence components.” For example in characteristic \(p\) the geometric fibre of \(x\mapsto x^p\) at \(a\) has equation \((x-a^{1/p})^p=0\). Vanishing on field-valued points need not be scheme-theoretic vanishing on such a fibre. The manuscript only uses field-valued points.
3. **Clarify the minor in 02, line 8.** Specify that its rows and columns are chosen in the dense liftable parts of the geometric branches. There is no need to lift arbitrary preselected values.

The first clarification excludes a genuinely false variant. In the local tensor setup take \(k=k'=K\) algebraically closed and \(E=\overline{K(s)}\) with \(s\) transcendental over \(K\), use identical primed and unprimed affine line charts with identity covers, and set
\[
 P=(x,1)^t,\quad Q_y=(1,-y)^t,\quad D=x-y,\quad
 f=1/(x-y),\quad e=1,\quad N_1=A_x=B_y=U=V=1.
\]
Take \(H,J_0\) identity, \(C=0\), and both scalar factors one. For \(w=w'=[1:-s]\) the full rank is one. Deleting \(x=s\) from the old row record domain by an arbitrary dense **E**-open makes the old row section empty and drops the restricted rank to zero. This example concerns only the stronger interpretation permitting such a deletion. The common old domains over \(K\) used by the supplied argument prevent it.

**Recommendation.** Accept the section comparison and its use, with the above minor clarifications. The independent projective-image proof is optional.
