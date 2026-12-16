# One question about specialization in positive characteristic

Could you check Lemma 9 in [the proof draft](prime-pinning.pdf), especially pages 11–13? It reconstructs the geometric step of [@syoummer's argument](https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/moving_poles.md). No matching theory is needed for this check. The denominator construction is in Lemma 8.

The parameter $w$ is generic over the old field $K$, and $H^{-\top}w$ is generic over the transported field $F_b'$. Both may be special over the common overfield $E$. Does the incidence argument in §5.3 preserve the rank of the restricted pairing on this particular fibre, including in the presence of inseparable branches?

The proof descends membership equations by a Frobenius power, obtains an upper bound by inclusion, then uses equation (14) at $D=0$ to recover the old nonzero minor. It never assumes a lift through the paired cover at that special point. The most useful objection would identify a missing dominance or field-of-definition hypothesis in either direction.
