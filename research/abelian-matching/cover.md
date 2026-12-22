# A conditional cover and fractional packing for changes of label

**[@syoummer](https://github.com/syoummer) · Codex-assisted research question and reduction.** The universal list property below is the open input of this note. The implication after it can be checked separately. Compare [the repository's improving-cycle cover, §4](../general-cover.md#4-making-light-cycles-pay-for-themselves), which also uses increasing masses. The family of cycles and the oracle here are different.

## The missing input

Let $F$ be a supplied perfect matching of a finite loopless multigraph. Its $n$ edges are the positions. Give them nonnegative rational weights $w_i$ with sum $W$. Charge a matching $M$ the weight of the positions it omits, and put $\delta(M)=\mathbf1_M-\mathbf1_F$.

**Universal list hypothesis.** Given these data, in deterministic polynomial time find at most $O(W\log^2(2+W))$ positions to pin and a polynomial list of actual matchings of charge strictly less than one. Require that for every matching respecting the pins, its difference $\delta(M)$ belongs to the **integer** span of the listed differences.

Equivalently, the list can consist of single flips on simple alternating cycles, including parallel two-edge exchanges. Split each symmetric difference into its disjoint cycles, none heavier than the original matching. The list and the pins in the hypothesis have to work simultaneously for all additive label maps.

For $W<1$ this input holds with no pins. All matchings are light. Drop unusable edges, take a matching lattice basis of each component by [Silina, Theorem 1.1](https://arxiv.org/pdf/2511.03863#page=2), and extend by $F$ outside. Compare degrees at one vertex to see that coefficients sum to one. Parallel edges can be handled by adding exchanges of physical copies of a usable edge. The same observation supplies generators on any specified set of positions of total weight below one, with $F$ fixed outside. The main difficulty for $W\ge1$ is finding sufficiently many such cheap tests and one small pin set.

## What the input would give

Let $L\le\mathbb Z^E$ be a subgroup supplied through membership queries on single cycle differences. One example is the kernel of the edge-label map to an abelian group. Let $\mathcal C$ consist of simple $F$-alternating cycles whose flips have difference outside $L$. Let $D$ be the minimum mass of a nonnegative fractional cover of these cycles by positions. A pin set hitting them all guarantees $\delta(M)\in L$ on every extension, by disjoint decomposition. Conversely, a missed cycle alone violates this guarantee.

**Conditional conclusion.** Assuming the universal list property, there is a polynomial algorithm returning a pin set and a fractional packing of actual cycles of $\mathcal C$ of total mass $d\le D$, with at most $O(d\log^2(2+d))$ pins. Only polynomially many membership queries are used.

First query the list procedure at weight zero. Its pin set must be empty. If all listed differences after splitting are in $L$, finish with the empty packing. Otherwise retain one offending cycle as a unit packing. Assume $n>0$.

For successive budgets $B=1,2,4,\ldots$, restart the integer masses $x_i$ at one. Put $r=\lceil\log_2(2n)\rceil$. In each of at most $t=8Br$ iterations, query with

$$w_i=\frac{2B x_i}{\sum_j x_j}.$$

If every listed cycle difference lies in $L$, the current pins work by the integer span guarantee. Return them and the last completed packing. Otherwise take an offending listed cycle $C$. Because its weight is below one, $\sum_{i\in C}x_i<\sum_i x_i/(2B)$. Record $C$ and double the masses of its positions.

If all $t$ iterations produce cycles, let $h$ be the largest number of recorded occurrences at any position. Then

$$
2^h\le\sum_i x_i\le n\exp(t/(2B))=n\exp(4r)<2^{8r}.
$$

Assign $1/h$ to every recorded occurrence, adding repeated cycles. This packing has position capacity one and total $t/h>B$. Save it. Weak duality and $D\le n$ force success by the first budget at least $n$. At success the saved packing has mass at least $B/2$, and the current input has total $2B$. This proves the bound. There are $O(n\log(2+n))$ calls and all masses have polynomial bit length. No exact minimum-charge nonzero cycle oracle is assumed.

## Why a direct directed reduction is delicate

Take triangles $acd$ and $bef$ joined only by the bridge $ab$. The unique perfect matching is $F=\{ab,cd,ef\}$. Replacing each nonmatching edge $uv$ by $u\to\mathrm{mate}(v)$ and $v\to\mathrm{mate}(u)$ gives a directed cycle $a\to d\to b\to f\to a$ even though there is no alternating cycle. The position $ab$ was used twice.

Another tempting approach is to declare all cycles outside $\mathcal C$ balanced. In $K_4$ let $F=\{12,34\}$ and give only edge 23 label one. The two triangles obtained by adding chord 13 to the nonzero alternating cycle 12341 are both nonalternating. This violates the [theta condition for a biased graph](https://arxiv.org/pdf/1610.06060#page=3). Neither example rules out another formulation.
