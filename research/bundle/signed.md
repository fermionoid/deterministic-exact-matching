# Summing over exceptional edges with a prescribed red count

**Executable result.** [signed.py](signed.py) solves a different restricted case from the [price argument](proof.md). It takes the actual integer red target. No tree decomposition, gain bound, or list of pinned edges is needed. This is a direct adaptation of [@syoummer's exterior correction, §57 of PR 2](https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/sections/057.md) and [extensor coding](https://arxiv.org/abs/1804.09448). We separate the exceptional edge count from the red count, reduce the crossing polynomial using equations valid on the requested layer, and use division-free path sums to evaluate the result. Draft and implementation developed with Codex for @fermionoid. The general polynomial-time question remains open.

## 1. Statement

Order the $n=2h$ vertices from zero. Give the edges unique indices, each with a bit for red and a separate bit for exceptional. The exceptional set $F$ is given or chosen heuristically. Its complement is the background. A layer $(r,j)$ prescribes exactly $r$ red edges and exactly $j$ exceptional edges, with arbitrary overlap. Let $E$ have size $m$.

For each layer the algorithm computes a binary alternating matrix of rank $\rho$ described below. It decides that layer and finds a witness deterministically in

$$
 2^{O(j+\rho)}(n+m+2)^{O(1)}
$$

bit operations. The bound holds for the rank delivered by the reduction, with no requirement to minimize it. Noncrossing background edges give $\rho=0$. In particular, a red/blue path, forest in suitable order, or noncrossing collection of mixed cycles permits arbitrary additional links of either colour, with the parameter counting only those links **selected**.

Testing all $0\le j\le k$ decides the problem with an extra budget $k$. For the original unbudgeted instance a positive answer at any layer suffices. A negative answer requires exhaustion of a certified range. One simple upper bound is

$$
 U=\min(r,|F\cap R|)+\min(h-r,|F\setminus R|).
$$

The program returns an explicit unknown if relevant layers remain. Taking both caps to be None gives a complete, potentially exponential procedure.

## 2. Reducing the crossing sign on the actual layer

Let $x_e$ indicate selection. Let $C$ consist of the crossing pairs of background edges, listed once with $e < f$. Write

$$
 Q(x)=\sum_{(e,f)\in C}x_ex_f\pmod 2.
$$

Crossing means that the endpoints strictly interlace in vertex order. Write a quadratic expression with one monomial for each unordered disjoint edge pair, a linear part, and a constant. Drop products of edges sharing a vertex and replace squares by the original variable.

For a family $A$ with known cardinality $d$ in every matching of the layer, the following vanish on that layer in $\mathbb F_2$:

$$
 x_i\left(\sum_{e\in A}x_e-d\right),\qquad
 \sum_{e,f\in A,\ e < f}x_e x_f-\binom{d}{2}.
$$

Use each vertex star with count one, the red edges with count $r$, and $F$ with count $j$. The second equation of a star is redundant. Use Gaussian elimination on the quadratic parts of those equations, retaining the accompanying linear term and constant. Reduce $Q$ by these rows. This only claims equality on the prescribed layer. In particular the second equation can use a bit of the count that its parity alone would lose.

The remaining square-free quadratic has an alternating polar matrix $A_0$. Choose $i,l$ with $`(A_0)_{il}=1`$ and take the two rows $a,b$. Adding $(a\cdot x)(b\cdot x)$ clears both pivot rows and columns in the polar matrix. The remaining block is the Schur complement of the invertible pivot pair, so the rank drops by two. Include the diagonal products $a_i b_i x_i$ in the linear bookkeeping, with the index running over all coordinates. Repeating gives

$$
 Q(x)=c+\ell\cdot x+\sum_{i=1}^{\rho/2}(a_i\cdot x)(b_i\cdot x)
$$

on the layer. Use whichever of the raw or reduced polar matrices has smaller rank. For each product use

$$
 (-1)^{uv}=\tfrac12\left(1+(-1)^u+(-1)^v-(-1)^{u+v}\right).
$$

The resulting $2^\rho$ linear characters are implemented by individual signs on edges and one overall sign. Hold the identity fixed when deleting edges in a witness search. It is valid for every surviving target matching.

**A rank gap.** Take the path on $0,\ldots,2h-1$ in blue, and add the $h$ red edges $i(i+h)$ for $0\le i<h$, with $h\ge3$. Use $F=\varnothing$. All red chords cross one another. The raw rank over $\mathbb F_2$ is $h$ for even $h$ and $h-1$ for odd $h$, since the matrix is the identity plus the all-ones matrix on the chords. At any prescribed red count, $Q=\binom r2$ on the layer and the reduced rank is zero. This is a separation for a fixed order. It gives no lower bound on rank after reordering.

## 3. One positive coefficient for all choices

For fixed $j$ work over the even part of the exterior algebra on $2j$ generators over the integers. It is commutative. Use the column

$$
v_u=(1,(u+1),\ldots,(u+1)^{2j-1})^\top.
$$

An ordinary edge contributes its character sign times $y^{w_e}$ above the diagonal of an alternating matrix. For $e=uv\in F$, $u < v$, additionally multiply by

$$
(-1)^{u+v+1}v_u\wedge v_v .
$$

At $j=0$ omit exceptional edges. Sum parallel entries. Form the Pfaffian for each character and combine with the indicated signed weights. Extract the coefficient of $y^r$ and the full ordered exterior product. Only matchings at $(r,j)$ can contribute.

Put all exceptional pairs first in a matching expansion. Moving whole pairs past each other has even sign. The sign of sorting the remaining background endpoints is precisely $(-1)^{Q(x)}$. Sorting the exceptional endpoints has its own sign $s$. Shuffling the two sorted sets into vertex order has sign

$$
 (-1)^{\sum_{u\in S}u-\binom{2j}{2}}=(-1)^{\sum_{u\in S}u+j},
$$

where $S$ is the set of exceptional endpoints. The edge factors cancel the shuffle, the character combination cancels the background, and the top exterior coefficient is $s$ times the positive Vandermonde on sorted endpoints. Hence the computed integer is exactly

$$
 \sum_{M:\ w(M)=r,\ |M\cap F|=j}
       \prod_{u,v\in S(M),\ u < v}(v-u) .
$$

Different choices of physical edges can give the same endpoint set. Every matching contributes positively. The value is generally not a count. This calculation performs no loop over exceptional tuples. Its exponential work is in exterior coordinates and character choices.

## 4. Evaluation by walks

For the matrix $A$ of one character write $J$ for the diagonal array of alternating pairs with upper entry one. The desired Pfaffian is the coefficient of $z^h$ in $\mathrm{Pf}(J+zA)$. At the next pair $a=2i,b=a+1$, let $T$ consist of the remaining higher vertices. Eliminating the tail, invertible over formal power series, yields the scalar factor

$$
 1+z A_{ab}
 +z^2 A_{aT} (I-z J_T A_{TT})^{-1} J_T A_{Tb}.
$$

This follows by the block Pfaffian formula and $J_T^{-1}=-J_T$. In particular the last column uses $A_{Tb}$ in this order. Multiply such factors from the lowest pair up, keeping degrees through $h$. A nonconstant term starts at $a$, traverses a matrix edge to $b$ and stops, or enters the tail. A tail arrival at $v$ steps to its canonical mate with sign $(-1)^v$ before the next matrix edge. Paired steps stay strictly above $b$ until the final matrix edge to $b$. Walks may repeat vertices. Their cancellations are already justified by the formal series. Inject the preceding product at the start at each degree. This avoids multiplying two arbitrary exterior elements, as each exceptional step adds only a two-form.

Every partial term of degree $l$ has used $l$ ordinary matrix entries, so discard those with red degree above $r$ or blue degree above $h-r$. For a basis mask, wedging generators $a'<b'$ vanishes on an overlap. Otherwise the sign is minus precisely when an odd number of set bits lie strictly between them. There are $2^{2j}$ masks and polynomially many vertices, degrees and steps. A term uses at most $h$ edge entries, each containing coefficients with $O((j+1)\log(n+2))$ bits. The number of summands has polynomial logarithm. The character sum adds at most $\rho$ bits before division by $2^{\rho/2}$, which is exact on the requested coefficient. This proves the bit bound.

To recover a witness try removing groups of edges, bisecting any group whose removal would leave the target coefficient zero. An edge that cannot be deleted remains necessary under further deletion. At most $2m$ nonempty groups are tested. The final edge list is checked on the original input.

## 5. Practical limits

The implementation uses dense bit positions for quadratic monomials when background crossings exist. Its memory use can grow quickly on dense graphs. A low-rank reduction is sufficient, not necessary. No theorem bounds the rank or the exceptional budget for arbitrary graphs. The cap protects against exponential work on an individual layer. Constructing the quadratic system itself still costs polynomial time and memory. The solver is independent of the price method, so it does not test its large prime sieve.

## 6. A limitation even with the best possible quadratic reduction

The following observation applies to **any** quadratic identity for the background sign that is valid on a whole layer, even one obtained by equations beyond our generator. It is a limitation of this rank parameter, independent of the order. The argument uses the six permutations of order three, the same obstruction to affine signs that appears in [PR 2, §12](https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/sections/012.md).

For even $t$ take a complete bipartite graph with $3t$ vertices per shore, with a designated partition into $t$ disjoint copies of $K_{3,3}$ covering all vertices. Make half of the designated blocks entirely red, the other half entirely blue, and choose the colours between different blocks arbitrarily. All $6^t$ products of internal permutations attain the exact middle target $r=3t/2$.

Suppose an exceptional class $F$ uses at most $k$ edges in **every** such product. At most $k$ designated blocks can contain even one exceptional edge. Otherwise select one such edge in each of them and extend in each block independently. Fix the permutations in these affected blocks, thereby fixing the exceptional count $j$ on the remaining product. Let $U_i$ be the binary span of the differences of the six internal matching vectors in each unaffected block $i$.

For any vertex order the background crossing sign on this remaining product is the sum modulo two of the permutation parities plus an affine term. Indeed, sort first by the fixed groups and orient each internal edge from the first shore to the second. Group reordering on the fixed background vertex set has constant sign, and changes in edge orientation are linear in the selected edges. Hence all mixed second differences between distinct free blocks vanish. The polar form of any representing quadratic must make $U_i$ and $U_l$ orthogonal for $i\ne l$, by taking four independent choices in the two blocks and then using bilinearity.

On each $U_i$ its restriction must be nonzero. Otherwise the quadratic would be affine on the translate of $U_i$ containing those six matchings. Each coordinate appears an even number of times in their sum, while exactly three permutations are odd. This contradicts affinity over $\mathbb F_2$. A nonzero alternating form has rank at least two. The subspaces have disjoint supports and are mutually orthogonal, so

$$
 \rho\ \ge\ 2(t-k)
$$

on that layer. In particular a method requiring small rank on every budget layer cannot achieve this uniformly just by reordering the graph and finding a better sign identity. This does not preclude early success at an easier layer, graph-specific preprocessing, or asymmetric treatment of a subset of solutions. Complete bipartite graphs are themselves a tractable case.
