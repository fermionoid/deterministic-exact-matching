# Correct the crossing sign only at the cheapest exact layer

**Research draft.** This is a follow-up to [the all-matchings sign calculation](signed.md) for [Chao Xu's integer Exact Matching question](https://chaoxu.prof/pages/open-problems.html). The [implementation](leading.py) has no exceptional edge parameter. It is polynomial when the new rank is logarithmic, with fixed polynomial-size prices. Section 5 gives a family where the old rank and the number of exceptions cannot both be small in the all-matchings calculation, while the new rank is zero. Section 6 explains a limitation. The [Lean file](../Leading.lean) verifies specific implications, not the whole algorithm. Developed with Codex for @fermionoid.

## 1. The difference between keeping all answers and keeping one

Let $G$ have $n=2h$ ordered vertices and $m$ separately indexed red or blue edges. Ignore loops. For a matching $M$ write $w(M)$ for its number of red edges. Let $\mathcal T=\{M:M\text{ is perfect},\ w(M)=r\}$. Give each physical edge a small nonnegative integer price $c_e$. A solution of **minimum price within $\mathcal T$** will be called a minimum. We never compute that minimum by a constrained optimization oracle.

For a matching, the Pfaffian sign in increasing vertex order is $(-1)^{Q(x)}$ with

$$
 Q(x)=\sum_{\{e,f\}:\ e,f\text{ strictly interlace}}x_e x_f \pmod 2 .
$$

Here $x$ is its incidence vector. The difficulty with trying to correct the sign simultaneously on every target matching is the rank obstruction in [the previous note, §6](signed.md#6-a-limitation-even-with-the-best-possible-quadratic-reduction).

**Observation.** For the decision problem, it suffices to correct the sign on every minimum. The signs on all strictly more expensive solutions may be arbitrary. We need a price variable in the Pfaffian to justify this restriction. Merely ignoring some terms of $Q$ and then evaluating all edges at unit magnitude would be unsound.

## 2. Eliminate products that cannot occur at a minimum

First remove strictly more expensive parallel copies with the same endpoints and colour, keeping original IDs. For disjoint edges $e,f$ let $U$ be their four endpoints. Ban their **product** if either the colour budget precludes using both or some other two-edge matching of $U$ has the same red count and strictly smaller total price. A minimum cannot contain both, because the other two edges give a valid replacement with all outside choices unchanged. The two individual edges may each be needed elsewhere. No edge in such a product is deleted on this basis.

The default price on $uv$ is

$$
 c_{uv}=d(n-d),\qquad d=|u-v|.
$$

Take four endpoints in cyclic order with consecutive positive gaps $x,y,z,t$ summing to $n$. The crossing pairing has lengths $x+y,y+z$. The two other pairings have lengths $x,z$ and $x+y+z,y$. The respective savings from removing the crossing are exactly

$$
 2yt,\quad 2xz .
$$

Thus either noncrossing repair suffices whenever it exists and preserves colour count. Subtracting one constant per colour and dividing by a common positive factor changes no comparisons on a prescribed layer. The implementation uses this normalization. Custom prices are allowed, with polynomial complexity measured in their numerical spread.

Drop the banned monomials also from the identities used in binary elimination. At a minimum, $x_e^2=x_e$ and incident products of distinct edges vanish. The vertex equations $\sum_{e\ni v}x_e=1$ and the red equation $\sum_{e\in R}x_e=r$ can each be multiplied by one variable. Also $\sum_{e<f\in R}x_ex_f=\binom r2$. Reduce the crossing form by the quadratic parts of those identities over $\mathbb F_2$, retaining the accompanying linear part and constant. These identities are only asserted on minima. Factor the remaining alternating polar form as in [signed.md, §2](signed.md#2-reducing-the-crossing-sign-on-the-actual-layer). We obtain a bit $b$, a linear form $\ell$, and pairs of linear forms $a_i,b_i$ satisfying

$$
 Q(x)=b+\ell(x)+\sum_{i=1}^{\rho_{\ast}/2}a_i(x)b_i(x)
 \quad\text{on every minimum}. \tag{1}
$$

The parameter $\rho_{\ast}$ is the rank actually found. It need not be the smallest possible rank. In particular, if every crossing pair can be repaired at the same red count, $\rho_{\ast}=0$ without any elimination. That special case also admits ordinary noncrossing interval dynamic programming. The algebraic test allows surviving crossings.

## 3. One-sided evaluations and a two-sided decision

Choose $B$ strictly larger than the number of perfect matchings. The code takes $B=2^{1+h\cdot\mathrm{bitlength}(\Delta)}$, with $\Delta$ the largest degree including multiplicities. Expanding at the first uncovered vertex gives the upper bound $\Delta^h$. For a binary linear character $\chi$ form an alternating matrix with upper entries

$$
 A_{uv}(y)=\sum_{e=uv}(-1)^{\chi_e}B^{c_e} y^{w_e}\qquad(u<v).
$$

An individual test is the exact integer $[y^r]\mathrm{Pf}(A(y))$. If nonzero it certifies existence regardless of (1).

Enumerate the characters obtained by adding to $\ell$ one of $0,a_i,b_i,a_i+b_i$ per pair. Indeed

$$
 2(-1)^{uv}=1+(-1)^u+(-1)^v-(-1)^{u+v}\quad (u,v\in\{0,1\}).
$$

If all $2^{\rho_{\ast}}$ tests vanish, their corresponding signed combination vanishes. After the common factor $2^{\rho_{\ast}/2}$ and the constant sign are removed, this combination is

$$
 \sum_{M\in\mathcal T}(-1)^{Q(x_M)+b+\ell(x_M)+\sum_i a_i(x_M)b_i(x_M)} B^{c(M)} .
$$

If a target exists, let the minimum price be $p$ and the number of minima be $u$. The sum is $B^p(u+Bz)$ for some integer $z$, since each minimum contributes positively by (1). This is nonzero because $0<u<B$. Thus testing every character is a complete decision procedure. There is no dependence on a budget for guessing the identities of exceptional edges.

**Witness recovery.** Keep one nonzero individual test with its actual weights, ordering and signs. At the least vertex the expansion is linear in its incident edges. Bisect those edges and retain a half with nonzero coefficient. Once a single edge is left, both it and its endpoints can be removed after subtracting its red bit from the target. Its fixed signed integer factor is nonzero. Continue on the rest. The weights are never re-normalized during these restrictions. This works even if the witness obtained is not a minimum. Deleting arbitrary zero-contribution edges permanently and later claiming they were individually necessary could fail with signed sums, so we use the first-vertex expansion instead.

**Evaluation and cost.** The division-free walk recurrence in [signed.md, §4](signed.md#4-evaluation-by-walks) is used over integers with a red-degree coordinate, without exterior variables. Each occurrence of an edge shifts by $c_e\log_2 B$ bits. The degree in the auxiliary walk variable never exceeds $h$, so intermediate bit lengths are polynomial in $n,m,\max c_e$. One may record the rarer colour instead at a fixed matching size. Total time is $2^{\rho_{\ast}}\mathrm{poly}(n+m+\max c_e)$ and working space is polynomial, since characters are streamed. With the default rank cap zero, a nonzero individual evaluation is always usable. Zero tests on only a proper subset of the characters imply **unknown**, unless an independent infeasibility check has already succeeded. Passing a rank cap of None requests complete search, potentially exponential.

## 4. A second reduction using one price for red-changing switches

This section gives a separate theoretical reduction. It is not needed by the code. It allows two-edge exchanges that change the number of red edges, and costs at most eight fixed positions, independent of the order of the graph.

Assume some target exists and consider its global minimum-price matchings. A move exchanges two selected edges for another pairing of the same four vertices. Write $g$ for its red change and $d$ for its price change. For $g\ne0$ write $s=-d/g$. A move is improving at price $\lambda$ if $d+\lambda g<0$. It is positive or negative according to the sign of $g$, not the sign of $d$. A zero-red improvement is impossible at any minimum.

**Claim.** From the polynomial list consisting of the slopes of all possible moves and a sentinel smaller than all slopes, one can choose a $\lambda$ and fix at most eight matching edges such that some global minimum survives and every surviving global minimum has no improving move entirely in the remainder at that price. Tied moves are allowed.

If no minimum admits two disjoint positive moves, use the low sentinel. There are no negative improving moves and a disjoint family of improvements has size at most one. Otherwise take the maximum, over all minimum matchings and all pairs of disjoint positive moves in each, of the lesser of their two slopes. Use this value as $\lambda$. Among a witnessing pair retain one move of gain two if available, and otherwise both of gain one. The retained moves have combined red change two and nonpositive adjusted change. Pin their original edges, at most four.

In any surviving global minimum those same moves are available. Two disjoint positive improving moves would contradict maximality of $\lambda$. Two disjoint negative improving moves in the remainder supply a subfamily of total red change minus two, using either one move of gain minus two or two moves of gain minus one. Applying that subfamily together with the reserved moves strictly decreases the original price and preserves the target. Therefore a packing of improving moves in the remainder has size at most two.

Among surviving minima choose one with a largest such packing. Fix its original edges as well, at most four more. A further improving move disjoint from those edges, in any surviving minimum, could be added to the designated packing in that matching, a contradiction. This finishes the proof. In the sentinel case only the last packing step is needed.

For each candidate $\lambda$ and each vertex subset of size at most 16, try all attainable internal counts by a small subset calculation. The vertex set is to be matched internally. On its complement, ban all products admitting strictly cheaper switches at $c+\lambda w$, including red-changing switches. Use (1) for this restriction and run the tests with **original** prices $c$ and the residual red count. The elimination hypotheses may fail on a wrong guess. A nonzero evaluation still gives a genuine solution. On the correct branch any cheapest residual target matching combines with the original designated pins to a global minimum. Hence its sign is correctly handled. Exhaustion gives a complete decision when all character tests on all branches are performed. The extra branch factor is polynomial, though large. This argument moves the obstruction to signs on local optima of an ordinary scalar price, without showing that those signs always have small rank.

## 5. An unbounded separation from correcting all signs

Take an even number $t\ge4$ of blocks of six vertices in consecutive order around the circle. In each put a $K_{3,3}$ between the first three and the last three. Colour the first $t/2$ blocks internally red and the rest internally blue. Add a blue link from the last vertex of each block to the first of the next, including the wraparound.

The graph is connected with minimum degree three and maximum degree four. Every edge is allowed. An internal perfect matching can be chosen independently in every block. Alternatively take every link and fill the remaining two-by-two blocks. No other link pattern is possible because each block has even order and only two links. The attainable counts are precisely $t$ and $3t/2$.

At $3t/2$ there are $6^t$ independent choices. For **any order**, consider any designation of exceptional edges using at most $k$ in every target solution. At most $k$ blocks contain an exceptional internal edge, since one such edge per affected block can be extended simultaneously to a product. Fix the permutations in those affected blocks. The argument of [the all-sign obstruction](signed.md#6-a-limitation-even-with-the-best-possible-quadratic-reduction) now gives rank at least $2(t-k)$ at one common exceptional count. Here is the short argument. In every untouched block the six permutations sum to zero as incidence vectors over $\mathbb F_2$ and exactly three are odd. Reordering changes the matching sign by a constant and a linear function on this fixed background vertex set. The sign on the six choices is therefore non-affine. Its polar form has nonzero, hence at least two, rank on the within-block difference space. Mixed second differences between different blocks vanish because the sign splits additively modulo two. The difference spaces have disjoint supports, so their ranks add.

For the new solver use the displayed order. The links have no crossings. All crossings inside a block admit a strictly cheaper same-colour replacement by §2. The resulting rank is zero for every target, with no exceptional edges. Thus both old parameters can be bypassed on this family, even with arbitrary growth in the number of solutions. This is a comparison of sign representations. The family itself also has a direct elementary solution.

### A wider family

The separation does not require a bounded-treewidth graph. Arrange $2a$ vertex groups of size $b$ cyclically with $a\ge4$ even. Use the complete bipartite graph between consecutive groups, colouring each such rectangle uniformly. Include every second rectangle in a chosen disjoint cover of the vertices. Colour half the cover red and half blue. Other rectangle colours are free. Every crossing either lies in one rectangle or uses two rectangles sharing a group. In the latter case swapping the two ends in the common group uncrosses while preserving both edge colours. Disjoint rectangles cannot interlace. The new rank is again zero.

There are $a\lfloor b/3\rfloor$ independent three-by-three subblocks in the cover. Fix any remaining internal pairs. The same argument gives rank at least $2(a\lfloor b/3\rfloor-k)$ for the old method on a subfamily of the layer $ab/2$, provided the exceptional budget covers all its solutions. The treewidth is at least $b$ by a $K_{b,b}$ subgraph. The degree-sum defect is at least $2ab-4b$. Both can grow.

## 6. Why this is not yet a uniform polynomial algorithm

**Follow-up.** [Propagating longer exchanges](conflicts.md#3-arbitrarily-long-paths) removes this example at width four. A [different cubic example](trade-barrier.md) survives even simultaneous exchanges on a growing number of edges.

Replace every edge of the first family by a private three-edge path. Give the first segment the old red bit and the other segments zero. In an unused path the middle edge is forced. In a used path both outside edges are forced. This preserves the solutions bijectively at every integer target. There are now no four-cycles, so no two-edge repair is possible, for **any** secondary prices.

On this graph the all-sign obstruction still applies at $3t/2$. With the original vertices first and each pair of new vertices consecutive, an unused path contributes a consecutive pair. For a used path write the two original endpoints in increasing order and place the two new vertices in path order. Moving the first new endpoint past the second original endpoint contributes one transposition. Moving a whole pair thereafter costs even parity. Hence the new sign differs from the old by the fixed parity of the number of original matching edges. Changing the vertex order adds at most a constant and a linear term. The lifted incidence vectors are affine in the old ones, even over $\mathbb F_2$, since the middle coordinate is one minus the original coordinate. All blockwise rank lower bounds at zero exceptions survive. Neither colour count is below two, so the elementary colour budget does not remove a disjoint pair either. Any quadratic sign identity obtained using just the algorithm's allowed relations has rank at least $2t$ here.

This bound still permits an early nonzero evaluation. It applies to a complete sign correction, not to all possible identity tests. It also explains the value of contracting degree-two paths before pricing. The [existing decision code](../decision.md) contains path reductions. A direct inverse reduction for the displayed subdivision simply reads the first red bit and identifies the two outside edges. The example does not imply hardness for the general problem.

## 7. Lean coverage

[Leading.lean](../Leading.lean) uses only Lean's Init. It formalizes the local four-point cost identities, the preservation of vertex incidence and red count under the replacement, noncancellation at the lowest price via an integer digit, and the four-term character implication by induction over a list of pairs. The theorem Leading.matchDecision is conditional on a finite list representing all target matchings up to permutation, a base bound, and the sign identity on the minima. Leading.uncrossedDecision derives the sign condition from the stated repair premise for every crossed pair. These are mathematical specifications. The file does not prove the Pfaffian identity, the efficiency of computing its coefficients, the Gaussian elimination implementation, or a bound on the rank for arbitrary graphs. The price-threshold variant in §4 is a paper proof only.

## 8. Workstation checks

The [original run](https://github.com/fermionoid/deterministic-exact-matching/tree/3e506aa3d45b27adb5be0cd05f20002f8f0ffdde/research/bundle) used CPython 3.13.17 with two workers, assertions enabled, standard library only. The later optional cycle propagation is disabled by default. From this directory the six work items were

~~~sh
python3 -B test_leading.py control 0 1
python3 -B test_leading.py all4 0 729
python3 -B test_leading.py random 371964 160
python3 -B test_leading.py ring 4 1
python3 -B test_leading.py ring 10 1
python3 -B test_leading.py ring 16 1
~~~

* The six all-blue matchings on $K_{3,3}$ have signed sum zero at unit magnitude. The flat-price plan had rank two. The default price reduced it to zero and gave a witness.
* The 729 labelled simple four-vertex absent/blue/red inputs gave 2,187 target queries. The price test recovered 820 witnesses and excluded 1,367 targets. Every query had rank zero.
* The 160 seeded examples on six, eight and ten vertices included parallel edges, zero prices and signed input prices. All 799 first-character integers matched the independent sum over actual matchings. On 169 queries the earlier rank was positive and the new rank was zero. At rank cap six the solver recovered 406 matchings, rejected 392 targets and returned unknown once. An unknown is not a negative certificate.
* On the three rings of §5 the observed ranks were zero and the numbers of price-dominated crossing pairs were 36, 90 and 144. Each run checked both attainable counts and one infeasible interior count, with the first-vertex recovery on the positive calls. At 96 vertices the targets 16 and 24 succeeded and 17 failed. The layer at 24 has $6^{16}=2{,}821{,}109{,}907{,}456$ matchings by the proof, not by enumeration. The complete 96-vertex test took about 480 seconds on the test machine, dominated by witness recovery on large integers. This is not a claim of speed over a dedicated ring solver.

The small checks compare the signed integer itself, not just the yes/no decision. In 30 selected nonzero-rank cases the code compared all characters in the decomposition up to rank six. These checks do not implement the separate threshold statement of §4.
