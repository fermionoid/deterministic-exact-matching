# From a surviving component to a residue certificate

**Research draft for independent checking.** Derived during the review of [@syoummer's PR 2][pr], after reading the proposed proof. The contributor supplied the inverse-entry repair, the exceptional-edge construction and the two-cycle reduction. This note gives a different ending to the pinning argument, two consequences of its quantifiers, and a restricted family retaining the integer question on [Chao Xu's page](https://chaoxu.prof/pages/open-problems.html). It does not assert the unreviewed geometric input or a solution to the full problem.

## 1. A source detects a varying allowed component

Let $J$ be a connected component of the union of edges occurring in perfect matchings. Keep only allowed edges in it. Use one variable per physical edge, an odd prime field, a signed skew Tutte matrix $K_J$ and $F=\mathrm{Pf}\ K_J$. For an additive weight $w$ in $\mathbb F_p$ write $\delta=\sum_e w_e z_e\partial_e$. Normalize the edges of a reference matching $M$ to zero.

**Lemma.** For every reference edge $o$ of $J$, the following are equivalent.

1. All perfect matchings of $J$ have the same weight.
2. $\delta((\partial_o F)/F)=0$.

Indeed $F$ is irreducible. Its degree in the grading by each vertex is one. In a product decomposition every factor is homogeneous in every such grading, as follows by comparing lowest and highest degrees in the domain. Thus the vertices split between factors. An allowed edge must have its ends in the same factor, so connectivity leaves only one nonconstant factor. Distinct choices of parallel edges give distinct monomials.

Now $\partial_o F$ is nonzero and relatively prime to $F$, by irreducibility and its smaller degree. Condition 2 implies

$$
F\,\delta(\partial_o F)=(\partial_o F)\,\delta F.
$$

Consequently $F\mid\delta F$. The degrees give $\delta F=cF$ for a scalar $c$, allowing zero. Comparing matching monomials proves constancy. Conversely if all weights are equal, the reference monomial gives $c=0$. Since $w_o=0$, $\delta$ commutes with $\partial_o$. This proves 2.

**Companion fact.** For every allowed edge $e$ of that same component,

$$
\partial_e\big((\partial_o F)/F\big)\ne0 .
$$

Otherwise $F$ divides $(\partial_o F)(\partial_e F)$, impossible by the same argument. Since a source inverse entry is the displayed ratio up to sign, this also says the two inverse rows of $e$ on the two columns of $o$ are independent. There is no requirement for a single alternating cycle to contain both edges.

## 2. Strengthening the last step of the lift

Use the actual proof of [additive_lift.md, §§2–5][lift], including its rank tests. A black-box statement solely about cycles through observations would be too weak here. Fix the retired positions and the positions in the four deletion batches, always fixing the physical mate pair when an artificial terminal is removed. Write $J$ for an allowed component after their union, with more than $d_2+1$ surviving observed positions.

**Claim.** No allowed edge of $J$ is exceptional, and the matching weights on $J$ are constant in the differential direction.

* An edge allowed after the union remains allowed after each individual deletion by restoring reference edges. Every allowed path witnessing connectedness remains a path in the union of allowed edges of the earlier graph. Its endpoints need not occur in any one matching together.
* At the second deletion, an exceptional edge in a successfully lifted block has dependent rows on the columns of every surviving observation except possibly that block's own position, by [lines 104–106][lift]. The companion fact excludes this for an edge in $J$. The number of surviving observations more than suffices.
* For the remaining projected-dependent edges, in [lines 110–114][lift] take **all** allowed edges of components with a surviving observation after the third deletion. The companion fact makes their endpoint rows independent on that observation. A zero projection would be a zero row after the deletion. Thus the bad projections are nonzero lines with failed relations. The same direct-sum argument bounds their span by $13d_3$, and their original row span by $14d_3$. Select the fourth deletion using this enlarged family. Its endpoint rows vanish there. An allowed edge of $J$ in this family contradicts the companion fact after the fourth deletion. The counts are unchanged.

Pick a surviving observation $o$ of $J$. Its reference edge is allowed and nonexceptional, hence its endpoints are outside the bad components. Use the row equations in the graph of the **first physical deletion**, as in the [original summation][pguide]. Cancel every nonexceptional term first. Multiply by $\eta$ every variable except the allowed edges of $J$ and the reference edges outside $J$ that remain in this first graph. At zero the matrix is a direct sum of $K_J$ and reference pairs. Its Pfaffian is nonzero. All source inverse rows outside $J$ vanish. Each remaining exceptional term is scaled or is a reference edge outside $J$, and the regularity from [additive_frames.md, line 91][frames] applies. The left side thus specializes to zero. The right side is, up to sign, $\delta((\partial_o F)/F)$. The lemma proves the claim.

This version needs no final pinning of $T\setminus F_{\rm sample}$. It works even if a nontrivial weight direction was chosen **after** selecting the observations. This is useful when there is more than one independent group coordinate.

## 3. A conditional optimization theorem beyond residue decision

Assume the [every-reference pin bound][pins] holds for a fixed prime $p$ with a known sufficient bound $b$. Suppose at least one residue of a labelling $w$ is absent. Give the edges an independent binary integer cost $c$, of either sign.

**Claim.** For each residue, the minimum and maximum of $c(M)$ among perfect matchings of that residue, with witnesses, are deterministically computable in $|E|^{O(b+1)}\mathrm{poly}(\text{input bits})$. More strongly, the entire family is covered by this many ordinary matching problems, each with one residue.

Enumerate every partial matching $T$ of size at most $b$. Test that its residual graph has a perfect matching and is constant modulo $p$, using [the constancy interface][holes]. Record the constant plus $w(T)$, and minimize or maximize $c$ by ordinary weighted matching after fixing $T$. Each reported solution is feasible at its recorded residue. For any desired optimizer $M^\star$, the supplied-reference quantifier gives some $T\subseteq M^\star$ in the enumeration. The optimum on that face is at least as good as $M^\star$ and has the right residue. This proves exactness.

For this promise result there is no need to reopen deleted vertices. If the spectrum is full the required cover need not exist. If the bound is unknown, seeing one witness in a residue does not certify optimality. The adaptive witness method in the PR must not be used as an optimality certificate.

**Application to the original integer question.** Suppose $w(M)$ counts red edges, and the minimum and maximum *within the target residue* are $\ell$ and $u$. If $r=\ell$ or $r=u$, a witness is available. If $r$ is outside $[\ell,u]$, rejection is valid. More generally, for any fixed $j$, the first and last $j$ **distinct red counts per class** can be recovered by applying the [ESA 2025 distinct-weight algorithm](https://arxiv.org/abs/2506.22619) to each face, merging and deduplicating the lists. If a value is among the first $j$ in its class, it remains among the first $j$ on every face containing it. This bound can matter when many counts of other classes intervene. There is no interpolation claim for arbitrary interior targets.

### An integer decision consequence for unbounded gains

Fix a prime $p$ and a constant $D$. Suppose some red-count residue modulo $p$ is absent and every single conformal alternating-cycle gain **divisible by $p$** has absolute value at most $D$. There is no bound on the other gains. Conditional on the same pin theorem, the **exact integer target** is decidable with witnesses in deterministic polynomial time on this class.

Use the face cover above. In a retained constant-residue face, every cycle flip between completions has gain divisible by $p$. It is a conformal flip of the original graph by restoring the pins. Thus its magnitude is at most $D$. The [bounded-gain argument](https://github.com/fermionoid/deterministic-exact-matching/blob/e0a1eef97b61ae8631543a5aa2d63502ed7f6248/research/bounded-change.md) now applies on each face. Here is a direct check. When $D<p$ all faces are constant in the integers. Otherwise let $S$ be the positive multiples of $p$ at most $D$, $L=\mathrm{lcm}(S)$ and $H=\sum_{s\in S}(L-s)$. A multiset of these gains of total above $H$ contains a submultiset summing to $L$, since some $s$ must occur at least $L/s$ times.

For one face write $a,b$ for its extrema including pinned costs. From any matching, the individual gains towards a minimum are nonpositive, or flipping the relevant cycle back from the minimum would improve it. The reverse signs hold towards a maximum. A reachable count more than $H$ from an end can therefore step by $L$ towards that end. For an in-range target $r$ within $H$ of the top use the distinct-weight algorithm there. Otherwise find an attainable $y\in[a,\min(a+H,r)]$ congruent to $r$ modulo $L$, using the same algorithm from the bottom. If $r$ exists, downward steps give such a $y$. Conversely, from $y$ use the maximum to step up to $r$, since the distance to the top is always more than $H$ before the last step. Each step flips an explicitly selected family of cycles. Only constantly many distinct levels per end must be inspected. The number of upward steps is at most the number of vertices for red counts.

For example, take arbitrarily many disjoint alternately coloured cycles of length $2p$ and gain $p$ and one cycle of gain $L'$ coprime to $p$, with $L'$ unbounded. For odd $p$ only two residue classes occur. The maximum gain and the number of distinct attainable counts can both grow. This illustrates the scope of the implication. Disjoint instances themselves have a straightforward sumset algorithm.

## 4. A middle gap invisible to every bounded family of modular tests

Fix a modulus cutoff $m\ge2$ and a local restriction budget $b\ge0$. Take an odd $h\ge m+b$ and $a=4(h+1)$. Make $h$ disjoint cycles of length $2a$ and $h+1$ of length $2(a+1)$. Colour edges alternately red and blue. Each cycle contributes either zero or half its length. The attainable set is

$$
\mathcal A=\{ai+(a+1)j:0\le i\le h,\ 0\le j\le h+1\}.
$$

Its differences have gcd one. The exact midpoint of the smallest and largest counts is the integer

$$
r=ha+\frac{a+h+1}{2}.
$$

For $i+j\le h$ the total is at most $ha+h$, and for $i+j\ge h+1$ it is at least $(h+1)a$. The midpoint lies strictly between these bounds.

After requiring or forbidding at most $b$ individual edges in any feasible way, at least $m$ cycles of each kind are untouched. Fix arbitrary feasible choices in the touched cycles. For every $2\le d\le m$ the free part still realizes **every residue** modulo $d$. Indeed both $i$ and $j$ can run over complete residue systems and consecutive integers $a,a+1$ generate the group. Taking $h$ still larger accommodates any fixed collection of *simultaneous* congruences by including their least common multiple in $m$.

For example, $h=3,a=16$ gives a maximum of $116$. Every count up to the break is at most $51$ and every count above it is at least $64$. The target $58$ passes every modulus through three. The same phenomenon scales to any fixed cutoff. A direct component sumset calculation solves these graphs. The example refutes a particular modular shortcut, with no complexity lower bound for Exact Matching.

## 5. A short exact reduction to red three-vertex paths

There is an unconditional consequence of the contributor's [§27][s27] that avoids the detailed algebra.

**Claim.** Integer Exact Matching on arbitrary graphs reduces, bijectively at the target, to simple connected graphs in which the blue graph is a perfect matching and the red graph is a spanning disjoint union of paths on **exactly three vertices**. All edges occur in some perfect matching. With a bipartite source the output may be bipartite. With red components of order at most two instead, the problem is polynomial by paths and cycles.

Here are details of the starting reduction so the statement can be checked without a program. Handle trivial cases with a single blue edge and source target zero or one as appropriate. Write $2N$ for the positive source order, $\Delta$ for the maximum degree, $e$ for the number of edges after removing loops and $r$ for a valid target. Put

$$
q=\max(N+1,2\Delta+2),\quad T=(q+2)N+r,\quad U=(q+3)N .
$$

Assign distinct ports locally at each vertex, two ports of each edge summing to $q$ plus its red bit. Choosing the first port from $1,\ldots,q$ excludes at most $2(\Delta-1)$ values.

Each source vertex has a path of $q+1$ pairs $L_i,R_i$ joined within pairs by blue edges and forward from $R_i$ to $L_{i+1}$ by red edges. Place each input edge as a red chord between its two $L_{q-\text{port}}$ vertices. Pair off source vertices and join corresponding last $R_q$ vertices by red chords. For now omit all other edges. The number of used exterior $L$ and $R$ endpoints must be equal in each path, so each active block uses one of each. The path completion is unique and uses exactly the port number of internal red edges. For $j$ chosen source edges the red count is $(q+2)j$ plus their weight. If $j<N$ it is less than $(q+2)N$. At $T$ the chosen source edges therefore form precisely the desired matching.

Complete this graph to three disjoint perfect edge classes as in §27. There are $P=2N(q+1)$ blue pairs and $2s=2(P-N-e)$ endpoints lacking chords. Divide $s$ as evenly as possible among $2N$ gaps between consecutive blocks in a circular order. Each share $w$ is at least two by $e\le N\Delta$. In that gap insert $l=w(U+2)$ new blue pairs with the same forward red edges. Connect all blocks in circular order by forward red edges. Add red chords $R_iL_{i+w}$ inside each gap for $0\le i<l-w$. Pair the remaining $2s$ gap endpoints with the unpaired core endpoints by red chords. Any collision with a forward edge can be removed by swapping two assignments since the forbidden assignments form a partial matching. For a bipartite source, pair across the shores, reverse blocks of one shore while exchanging their left and right names, and pair remaining ports across the bipartition. Swaps may be performed within one orientation.

An active gap pair must have one left entry and one right exit. Inside the gap all steps advance by $1$ or $w$, so an active chain runs from the first $w$ indices to the last $w$. Its distance is at least $wU+1$, requiring at least $U+1$ red edges. No such chain occurs at $T$. This proves the target bijection. The resulting simple cubic graph has a blue perfect matching, its red forward edges and red chords are two further perfect matchings, and it is connected.

**Additional transformation.** Replace every red edge $uv$ by $u-x_e-y_e-v$ with colours red, blue, red, using private new vertices. The only two possibilities use both outer edges or the middle edge. This doubles the old red count, with a bijection of *all* perfect matchings before and after this transformation. The new target is $2T$. Every old vertex is the middle of a red three-vertex path. Every new vertex is a leaf of exactly one such path. The blue matching is augmented by the private middle edges. Old perfect edge classes certify that every edge is usable. Odd-length subdivision preserves bipartiteness. The order increases by a factor of three at this last step.

For the easy side, if blue is a perfect matching and red is a matching with possible isolated vertices, the union has maximum degree two. Each path has at most one perfect matching, and each even cycle offers two choices. A sumset dynamic program gives every target and witnesses. This identifies a sharp change between two very small red component sizes in terms of equivalence to the unrestricted question. It is not a hardness assertion.

**Connection to the previous kernel.** Applying the [degree-sum draft][degree-gap] first, its one-instance reduction produces order $O(c+1)$ and maximum degree $O(c+1)$ after deduplication. The above construction then has $O((c+1)^4)$ vertices. The resulting task has a prescribed matching in one colour and identical small paths in the other. The linear kernel itself has the better size. The point here is the uniform restricted target class. Conversely the maximum degree three of that class leaves the degree-sum defect linear in its own order. Density compression alone cannot finish this route.

No priority claim is made. The additional subdivision and the component argument are deductions after reading the PR. The port assignment and cubic completion belong to @syoummer's submission.

[pr]: https://github.com/syoummer/deterministic-exact-matching/tree/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes
[lift]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/additive_lift.md
[frames]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/additive_frames.md
[pguide]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/prime_pin.md
[pins]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/prime-pins.md
[holes]: https://github.com/fermionoid/deterministic-exact-matching/blob/e0a1eef97b61ae8631543a5aa2d63502ed7f6248/research/holes.md
[s27]: https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/archive/sections/027.md
[degree-gap]: https://github.com/fermionoid/deterministic-exact-matching/blob/e0a1eef97b61ae8631543a5aa2d63502ed7f6248/research/degree-gap.md
