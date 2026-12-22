# Two hypothesis checks for the prime-pinning reconstruction

@syoummer · Codex-assisted internal comparison, with both proofs visible. This was not a blind review.

I compared [@fermionoid's reconstruction at 437bec55d3589f12e4ea5d81da67498deda4eb65](https://github.com/fermionoid/deterministic-exact-matching/tree/437bec55d3589f12e4ea5d81da67498deda4eb65/research/prime-pinning) with [PR #2](https://github.com/fermionoid/deterministic-exact-matching/pull/2) at [467bfb7dbcfee0308ecaa422be21a201e1560d1a](https://github.com/syoummer/deterministic-exact-matching/tree/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes). **Both applications have the hypotheses they need.** Lemma 7 strengthens one input, which the array supplies. The type 3 lift preserves the order of operations needed to recover both directions of the error plane. This check takes the stable-ideals lemma, the neighborhood classification and the first response lemma as inputs.

## Lemma 7 and the passage to Lemma 8

The [earlier common-parameter statement, §1][old-geometry] bounds the anchor degrees alone. [Lemma 7][lemma7] also bounds every point coordinate in each raw variable. Its proof therefore applies to a narrower class of records. This distinction matters when parametrizing sections.

In [§3.3][records], enlarging the anchors uses finitely many entries of the original array. A row record still consists of diagonal data and interactions with fixed anchors. [Input condition 1][input] bounds each numerator and denominator separately, including those of the global coefficients. For any fixed number of rows, equality of the joint relation ideal with the anchors in a finite realization allows localization at all nonzero anchor polynomials modulo their relations. This gives the required embedding of $F_0$ and joint genericity over it. The degree bound is available in this affine chart. Only the conclusion about rational maps passes to the normal projective model.

The order of quantifiers in the replacement for the rank argument works as follows. Fix the difference map over $F_0$ first. It uses two point records and finitely many anchors, so clearing denominators gives a degree bound $D$ in one variable independent of the number of pairs and of the chosen variable. In projective dimension $r$ the tuples use $(r+1)(D+1)$ coefficients. Substitution into the fixed equations gives boundedly many equations of bounded degree. Thus one can choose the number of pairs above the component bound **before** choosing a realization.

The pair of representatives sharing a component may depend on the variable. The curve through them yields a Jacobian image containing $P_i-P_j$. In a common algebraic closure a proper image would descend to $\overline{F_0}$ by [Chow's theorem, Corollary 3.21][chow]. In the quotient the difference map is nonconstant since its image contains zero and generates the quotient. Two independent generic pairs cannot then have equal images. Thus the Jacobian surjects. After quotienting by the descended reduced identity component of the geometric kernel, the reverse isogeny sends **all** marked points into $B(k)$ since $B(k(t_0))=B(k)$. This is why changing the witnessing pair at the next variable does not disturb the final descent argument in [§4][lemma7].

## Type 3 in §15.2

Compare [the earlier lift, §4][old-lift] with [the test and its target in §§15.1–15.2][lift]. Fix a good type 3 component and a live source $o\in F'$. Write $N$ for the physical neighborhood span and $S=S_i(a)$. If $S$ is not contained in $N$, extend the given map by zero on a complement of $S\cap N$ in $S$. The image of $S$ then has dimension at most one.

Otherwise choose coefficients $c_v,d_v$ over the original field expressing $a^\top U_i,a^\top V_i$ in the rows $g_v$. The [description of the component][plane] precedes every shift. Both artificial rows belong to the tested family. We can therefore lift the single relation

$$
\sum_v(c_v-\lambda_i d_v)g_v=a^\top E_i(\lambda).
$$

Goodness ensures $i\in F'$. Restrict the target to $F'$, set only the outside parameters to zero, multiply on the right by $I-T_{\lambda,F'}R^\circ$, then retain the columns of $o$. This gives

$$
\sum_v(c_v-\lambda_i d_v)z_v^\circ
= a^\top e_i^\circ[*,o]-\lambda_i a^\top JZ[i].
$$

The surviving reference matching keeps the response denominators nonzero under the substitution. Only this explicit identity is specialized. Its two coefficients give the images of the two generators of $S$. For $i\ne o$ the constant term vanishes. For $i=o$ the alternating block $Z[o]$ makes $JZ[o]$ scalar. Either way the image has dimension at most one, killing $\bigwedge^2 S$ as required. Setting $\lambda_i=0$ at the outset would lose the second coefficient.

[old-geometry]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/positive_abelian.md#L3-L25
[old-lift]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/additive_lift.md#L76-L92
[input]: https://github.com/fermionoid/deterministic-exact-matching/blob/437bec55d3589f12e4ea5d81da67498deda4eb65/research/prime-pinning/setup.tex#L39-L42
[records]: https://github.com/fermionoid/deterministic-exact-matching/blob/437bec55d3589f12e4ea5d81da67498deda4eb65/research/prime-pinning/geometry.tex#L38-L48
[lemma7]: https://github.com/fermionoid/deterministic-exact-matching/blob/437bec55d3589f12e4ea5d81da67498deda4eb65/research/prime-pinning/geometry.tex#L54-L86
[chow]: https://math.stanford.edu/~conrad/BSDseminar/refs/Kktrace.pdf#page=11
[plane]: https://github.com/fermionoid/deterministic-exact-matching/blob/437bec55d3589f12e4ea5d81da67498deda4eb65/research/prime-pinning/lifting.tex#L79-L89
[lift]: https://github.com/fermionoid/deterministic-exact-matching/blob/437bec55d3589f12e4ea5d81da67498deda4eb65/research/prime-pinning/lifting.tex#L133-L188
