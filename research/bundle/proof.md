# Combining unknown exceptional edges in Exact Matching

**Research draft, for independent review.** The question is [Chao Xu's Problem 1](https://chaoxu.prof/pages/open-problems.html). This note builds on [@syoummer's blue-width construction](https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/blue-width.md) and the [three-gain work](../hexagon.md) related to [@NickGuAI's PR](https://github.com/fermionoid/deterministic-exact-matching/pull/1). The tree regions and signed modular filter are from the former. The vector integration argument uses [finite types](../finite-types.md). The additions here are the simultaneous score conditions, the common price and local offsets, and their combination for a two-colour background. Prepared with Codex for @fermionoid. No priority claim.

## 1. The integer target

Let $G$ be an undirected loopless multigraph with separate edge identifiers, with red labels one and blue labels zero. Write $E=E(H)\,\dot\cup\,F$. The spanning background graph $H$ can have **both** colours. The edges $F$ can have arbitrary endpoints and either colour. Given a red target $r$ and a budget $k$, find a perfect matching $M$ with

$$
 w(M)=r,\qquad |M\cap F|\le k,
$$

or prove there is none. The exceptional edges themselves are never guessed. The bound counts only those **used** in a solution. For the ordinary decision problem one can take any certified upper bound for a target solution, for example the unrestricted maximum of $|M\cap F|$ or the bound in §9. A negative answer at an arbitrary budget only rules out solutions within that budget. A bound $s$ or $D$ below is a promise on the background gains.

The gain of a simple even cycle is the difference of the two alternating red counts, with a parallel replacement allowed. We need a bound only for cycles lying in $H$ whose vertex deletion leaves a perfect matching in **$G$**. Denote their nonzero absolute gains by $S$. Let $P$ be the explicit input size including a supplied tree decomposition of $H$ of width $t$.

**Proposed theorem.** With a supplied bound $D$ on the absolute gains, the problem above, including witness recovery, has a deterministic algorithm of bit complexity

$$
 2^{O((k+1)(t+1+\log(k+2)+\log(D+1)))} (P+2)^{O(1)}. \tag{1}
$$

Alternatively, if $|S|\le s$ for a fixed constant $s$, there is a bound

$$
 2^{O_s((k+1)(t+1+\log(k+2)))} (P+2)^{O_s(1)} . \tag{2}
$$

The gain magnitudes in (2) may grow with the input. The algorithm need not know their list. A tree of items of boundary width $O(t+1)$ and height $O(\log^2(P+2))$ suffices instead of the tree decomposition. Throughout, $k$ can be capped by half the order and $D$ by the order. An edgeless or empty input is handled directly.

When $H$ is all blue and $F$ all red, $r=k$ forces exactly $k$ marked edges and the blue-width argument already applies. For a coloured $H$ a region with fixed endpoints may have linearly many attainable counts. Guessing one value per region reintroduces $P^{\Theta(k)}$ possibilities. The purpose of the proof is to replace those counts by **one shared price** and a bounded menu of deviations at each region. A useful special case is a background with gains in $\{1,b,b+1\}$ even when no affine vector encoding on the original edges exists. We give a separate direct check of this case in §7.

The proof is independent of the fixed-prime pinning conjecture. It works at the actual integer target. The bound becomes polynomial for fixed $s$, $t=O(\log\log P)$ and $k=O(\log P/\log\log P)$. It does not guarantee any such decomposition for an arbitrary input.

## 2. Regions and their additive statistics

Use one leaf per edge of $H$ supported on its endpoints and one marker leaf per vertex supported on that vertex. There are $N=|E(H)|+|V|$ leaves. Order them in a rooted full binary tree. At a node $a$ write $V_a$ for the union of supports below it and $B_a$ for those vertices appearing both below and outside it. Let $b=\max |B_a|$ and $h$ be the height. Attach the leaves to bags containing their supports and resolve all branchings by binary merges, suppressing unary paths. Every boundary lies in a bag by connectedness. Rebalance each heavy path by a balanced ordered binary tree on its light subtrees in order followed by its terminal leaf. Recurse inside light subtrees. Each new interval is an old subtree with at most one descendant subtree removed, hence its boundary lies in at most two old boundaries. Each light step halves the size. Thus $b\le 2(t+1)$ and $h=O(\log^2(N+2))$.

A legal state at $a$ is a mask $S_a\subseteq B_a$ interpreted as the covered set $U_a=(V_a\setminus B_a)\cup S_a$. Each selected item covers its support once. Child covered sets must have disjoint union equal to the parent set. Choose an order of boundary vertices at each node, padding masks by zeros to length $b$.

A region is the subtree of a top node $a$ with optionally a descendant subtree at $z$ removed. Prescribe top and hole states. Markers in the region cannot be selected. A hole supplies $U_z$ in sorted order, and need not be feasible on its own. Without a hole use $U_z=\varnothing$. The actual edges in the region must cover exactly $W=U_a\setminus U_z$, with $U_z\subseteq U_a$. Conversely any matching on those vertices using just the region's edge leaves works. Indeed a vertex whose appearances lie entirely below an intermediate node must be covered there, including coverage supplied by the hole. All boundary masks are then determined by actual coverage. The empty region $a=z$ needs identical states. These are polynomially many regions with $2^{O(b)}$ state choices.

Drop a region state unless $G-W$ is matchable, by ordinary matching. This loses no regional solution in a true matching or in a composition extending to one. If the region is retained, every local matching extends by the same exterior matching for the purpose of applying the gain hypothesis. In a fixed global decomposition the different regions' sets $W$ are disjoint. Replacing the matching in any combination of them at the same states is valid, including if one region lies inside another's hole. Every cycle of a symmetric difference in a retained region is an eligible cycle.

### A bounded vector statistic

Use one of the following encodings. In (1) take dimension $d=1$ and the actual scalar gain $\phi(g)=g$, with bound $B=\max(1,D)$. For (2) list the positive magnitudes $a_1,\dots,a_s$, allowing a smaller list. Make a matrix with every integral row $z$ of $\ell_1$ norm at most four such that $z\cdot a=0$. Take an integral basis over the rationals for its kernel, by clearing denominators. Read row $i$ of the resulting matrix of basis columns as $\phi(a_i)$, extend by oddness and put $\phi(0)=0$. Since $a$ is in the kernel, there is a rational price vector $\beta$ with

$$
 \beta\cdot\phi(g)=g .
$$

There are only finitely many possible small relation matrices at fixed $s$, so $d$ and $B=\max(1,\max_g\|\phi(g)\|_\infty)$ are bounded computably in $s$. Use a dummy zero coordinate when no nonzero gains occur. The map respects every signed relation of length at most four.

For every retained region state choose a reference matching $T_0$ and give a matching $T$ the statistic $u(T)$ obtained by summing $\phi$ of the gains of the cycles of $T_0\triangle T$ toward $T$. Then

$$
 w(T)=w(T_0)+\beta\cdot u(T).
$$

The statistic changes by $\phi(g)$ on every single flip. Indeed sum the prescribed increments along paths in the one-skeleton of the local matching polytope. Boundaries of two-faces generate closed walks as integral chains, since the polytope is contractible and higher cells do not affect first homology. A two-dimensional zero-one polytope has at most four vertices by projection onto two independent coordinates. The increments sum to zero around every such face by the relation property. Edges of the matching polytope are single flips, since the minimal face on two matchings is precisely the cube of independent flips on their symmetric difference. This follows by setting all other edges to zero and taking the midpoint. This proves path independence and the symmetric-difference formula between **any** two local matchings.

The statistic is local to a region state and needs no global edge realization. For a fixed split into child states it is a fixed translate of the sum of child statistics. Compare the two references glued at that split to the parent reference once by symmetric difference. All subsequent child changes are independent flips inside their own sets of covered vertices. Store this translation. Every coordinate is bounded in magnitude by $NB$.

If an input list is needed, try all subsets of $\{1,\dots,|V|/2\}$ of size at most $s$. For a wrong list skip a trial if a gain is undefined, a coordinate bound fails or a table inconsistency occurs. Bound all loops by their declared ranges. Accept only checked witnesses. A correct list is among the trials. This permits a one-sided search with any guessed list and a complete decision under the stated promise.

## 3. One score for all regions

Choose a nonnegative integral score $c$ on items, add the two endpoint marker scores for an edge of $F$, and use the ordinary item score for an edge of $H$. We require the following simultaneously for every retained region and state.

1. At each exact scalar red count the maximum score is unique among local matchings of that count.
2. At each fixed vector statistic, no two score maximizers can differ by exactly two disjoint flips with opposite **nonzero** red gains. The statistic of those flips sums to zero by oddness.

The second requirement does not demand uniqueness at every vector. This distinction avoids assuming a linear edge representation of $u$.

At each binary merge $a$, concatenate the two child masks into the integer $m_a<2^{2b}$. Assign local charge

$$
 q_a\big((N+1)m_a+w_{\rm left}\big), \tag{3}
$$

where $w_{\rm left}$ counts actual red background edges selected in its left subtree. Markers make no contribution to this last count. In a region, ignore any red charge inside a hole but use its prescribed coverage. For a fixed split the charge is additive up to the fixed mask term.

Choose the $q_a$ bottom up. For every region with this top, every choice of boundary states and each **scalar** count, form the candidate lines in $q_a$ by trying child masks and child scalar counts, using the optimal child scores. Repeat for each fixed **vector** value using child vector tables and their translation, with the physical red counts given by the references and $\beta$. Only previously chosen charges enter the intercepts. A leaf has at most one legal choice, and there is no choice inside an empty region. At each entry forbid the nonnegative integer intersections of all pairs of lines of different slopes. Choose the least remaining nonnegative integer. Then save winning scores and representatives in both tables. The number of lines and forbidden choices is bounded by $2^{O(b)}(N(B+1)+2)^{O(d+1)}$ per merge, up to factors depending only on $d$. This bound also holds for the numbers $q_a$. Ancestor decisions do not multiply these numbers.

For scalar counts, equal slopes imply the same child masks and left red count, hence also the right red count. The first requirement follows by induction. For the second, if two tied vector maximizers differed by the two indicated cycles, their slopes must agree. Consequently they have identical child covered sets. Each cycle is confined to one child, since the occupied sets of the two children are disjoint and unchanged. Equal left scalar counts force both cycles to be in the same child. Their vector changes cancel there, so the tied restrictions must both maximize for the same child vector. This contradicts induction. This argument allows other equal-slope vector ties. A child's optimum at its fixed vector cannot be improved without improving its parent, since each fixed vector fixes its scalar count.

Distribute the score linearly to the item leaves. The contribution of each mask bit is charged to every item of the corresponding child containing that vertex. In any legal selection a set bit is paid exactly once. The second part of (3) is charged to every red background leaf of the left subtree. For two choices on a region with the same boundary states, contributions from outside the region to the distributed mask terms are identical because the set of physically covered vertices is fixed. Inside the region any charge due to the supplied hole is constant as well. Ancestors' left-count charges add a common multiple of the physical red count to the regional score. Thus both requirements persist on the actual physical edge scores. Recompute the regional tables using these final scores, keeping one representative per scalar count and the maximum score per vector. The sum of all edge scores is bounded by

$$
C=2^{O(b)}(P(B+1)+2)^{O(d+1)}
$$

up to a computable factor in $d$. This is a bound on the numerical range, which is needed for interpolation.

## 4. A common price removes the power of n per region

Fix the number $j\le k$ of exceptional edges in a solution. Consider any highest-scoring solution $M$ with the required red count and exactly $j$ exceptional edges. Temporarily fix these exceptional edges, the skeleton of their marker leaves and the boundary states on it. Section 5 explains how to avoid fixing these choices algorithmically. The remaining choices are independent regional matchings. Index the regions by $i$ and write $M_i$ for the chosen local matchings. Every $M_i$ is the unique scalar winner at its own red count by §3.

Put $u_{\ast}=\sum_i u_i(M_i)$. The tuple $M_i$ maximizes total score at this vector sum, since the vector sum determines the total red count for the fixed structure. For a price $\lambda\in\mathbb R^d$, a local best response maximizes

$$
 c_i(T)-\lambda\cdot u_i(T).
$$

**Local diameter.** At any price, two best responses differ in their vector statistics by at most $L=B((2B+1)^d-1)$ in infinity norm. Indeed each cycle between them can be flipped separately. The adjusted gains are nonpositive and sum to zero, so each is zero. If two cycles have the same nonzero vector change, flipping the first alone and flipping the second alone give equal-scoring best responses of the same vector. Those two matchings differ by two opposite nonzero scalar flips, forbidden by §3. Only $(2B+1)^d-1$ nonzero types remain, proving the bound.

**Selecting a price.** For each region use convex combinations of its finitely many local choices. Maximize total score with each region having mass one and the sum of the vector averages equal to $u_{\ast}$. The original tuple ensures feasibility. By linear programming duality there is a common price $\lambda$ for which every choice used with positive mass is a best response. A basic optimal solution has at most the number of regions plus $d$ positive variables. Thus at most $d$ regions are fractional. Round each fractional region to any one supported choice. This gives a best-response tuple $N_i$ with

$$
 \left\|\sum_i u_i(N_i)-u_{\ast}\right\|_\infty\le dL .
$$

The price is used for existence. No linear program depending on the unknown structure is run.

**Proximity.** Keep the rounded total vector fixed and choose a tuple of best responses with that total minimizing the total symmetric difference from the $M_i$. List the cycle changes from $M_i$ to $N_i$ over all regions. Adjusted gains are nonnegative by reversibility from $N_i$. If any nonempty sublist of the vector changes sums to zero, making just those flips in $M$ preserves the target and the exceptional edges. Its score gain is the sum of those nonnegative adjusted gains. Optimality of $M$ forces equality, so every such gain is zero. Reversing the sublist in $N$ would preserve the rounded vector and all optimal responses while decreasing the symmetric difference. This is impossible.

A zero-sum-free list of integer vectors bounded by $B$ in dimension $d$, whose sum is bounded by $dL$, has length at most a computable $J(d,B)$. For an elementary proof call a vector type frequent if it occurs at least $R=(d+1)!(B+1)^{d+1}$ times. Zero cannot lie in the convex hull of the frequent types. Otherwise take an affinely independent subcollection expressing zero and clear denominators. Cramer's rule gives a nonempty zero sum with each multiplicity at most $R$. For each possible nonempty subset of types whose convex hull excludes zero find a rational separating vector $h$ with $h\cdot v\ge1$ on that subset. The maximum of the resulting $\ell_1$ norms is bounded computably in $d,B$. The infrequent terms are fewer than $R(2B+1)^d$ in total, and the sum over frequent terms has norm at most $dL+BR(2B+1)^d$. Taking the dot product gives the required length bound, also allowing an empty frequent set.

For each region compute the vector of any canonical best response $N_i^0$ at this price. By local diameter and proximity the chosen $M_i$ has a vector of the form

$$
 u_i(N_i^0)+z_i,\qquad z_i\in\mathbb Z^d,\quad \|z_i\|_\infty\le L+BJ(d,B). \tag{4}
$$

Hence a constant menu at fixed $s$ suffices per region. Given an offset, obtain its scalar red count using $\beta$ and use the unique winner of the **scalar** table there. Reject the local option if the count is invalid or the returned winner does not have the indicated vector. The actual $M_i$ always passes.

**Explicit scalar bound.** In dimension one take the statistic to be red count up to translation. If a region is fractional, take two supported choices bracketing its average. Flip their cycles consecutively until first crossing that average. Every intermediate matching is still a best response and each step has magnitude at most $D$. Thus one can arrange a rounded discrepancy at most $D$ even for a large region. In a zero-sum-free list with this bound on the sum, order the terms by taking the opposite sign to the current partial sum whenever possible. All partial sums stay in $[-D,D]$, including after one sign runs out. They are distinct, so at most $2D$ terms occur. The local diameter is at most $D(D+1)$ by counting the nonzero integer types. It suffices in (4) to take

$$
|z_i|\le 3D^2+D . \tag{5}
$$

At $D=0$ take only zero.

**Making the price independent of the description.** All potential comparisons of local responses have integral normals of norm at most $2NB$ and right sides bounded by $2C$. Only the resulting weak sign pattern matters, with ties resolved by a fixed order. A finite universal list of rational prices hits every such pattern. For example, for each pattern impose its equalities, replace strict inequalities by margin $\epsilon$, and impose $0\le\epsilon\le1$. Split each price coordinate into two nonnegative parts. If the pattern is feasible, the maximum margin is positive and attained at a basic solution, as the nonnegative-variable polyhedron has no line. By Cramer's rule all coordinates can be taken with a common denominator and numerators bounded by twice $(2d+1)!\,(2NB+2C+2)^{2d+1}$. Enumerate that rational grid, without enumerating sign patterns. Its cardinality is $2^{O_d(b)}(P(B+1)+2)^{O_d(1)}$. Preserve **all** ties at the selected price. For a scalar one may simply use breakpoints of all regional upper envelopes and one representative in each intervening interval, including both tails.

## 5. Encoding the unknown choices without a tuple of edges

Fix $j\ge1$. A selection of $j$ exceptional edges occupies $2j$ distinct marker leaves. Keep the paths to these leaves from the root and suppress unary chains including an initial one. This gives an ordered binary skeleton with $2j$ leaves and $2j-1$ branches. Each endpoint of each exceptional edge has a distinct role, with roles numbered by slot and then increasing vertex ID within the slot.

A description consists of the following.

* The ordered shape, a permutation assigning roles to the leaves, and the actual depth in the item tree of each branch.
* Boundary masks of each branch, its two immediate children in the item tree, and each marked leaf. The top state at the item root is empty.
* One price from §4 and an offset for each region as in (4) or (5).

The regions are the part above the first branch with that branch as its hole, and for each skeleton edge the subtree starting immediately below its parent branch with the lower endpoint removed. These $4j-1$ regions, the branch nodes and the marked leaves partition the tree. Empty regions are permitted. Each branch has a representative role, its first descendant leaf. Each region is handled by its hole's representative. No vertex IDs or actual item tree nodes are guessed. At most

$$
 A=4^{2j}(2j)!(h+1)^{2j-1}2^{b(8j-3)}\,Q\,T^{4j-1}
$$

descriptions are needed, where $Q$ is the price list size and $T$ a bound on the offset menu size. In the scalar case take $T=2(3D^2+D)+1$.

Given a candidate edge for just one slot, both its roles know their physical marker leaves. Do all the following locally as in the [original tree description](https://github.com/syoummer/deterministic-exact-matching/blob/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes/blue-width.md#4-describing-a-matching-without-enumerating-red-edge-tuples).

1. At each ancestral branch find the ancestor at the specified depth. Check strict depth order and the next direction. Record a required equality between that ancestor's ID and the representative's ancestor ID, separately charging the two signed terms to their own slots.
2. The representative checks the actual branch masks, the disjoint merge of child covered sets and its sign. Each role checks its own marked leaf. The region representative locates both ends on its own path, checks the prescribed states and obtains its table winner as in §4. Invalid descriptions contribute zero. The regional table is selected by the fixed price and offset. The actual edges used in a regional winner must be retained for this lookup.
3. Require that the sum of regional binary codes equal the binary code of the actual selected background edges. Each code is the sum of $2^{\mathrm{id}(e)}$ over those edges, with background IDs starting at zero. The actual matching supplies its terms one edge at a time. Until ancestor agreement is established, regions could overlap and a code sum could carry. No inference from a code sum alone is used.

For a merge of covered sets $U,V$ in left and right order its sign is $(-1)^{|\{(u,v)\in U\times V:u>v\}|}$. Regional signs include precisely their own merges, treating the hole as sorted. Multiply all branch and regional signs and the permutation sign taking the leaf roles to their slot order. Each factor except the role permutation depends on only one edge in one slot. Denote the product by $\sigma$.

If every equality holds, the representatives identify the actual common ancestors. The opposite directions at a branch prove it is the least common ancestor. Recursing from the top proves the described tree is the true skeleton. Regions are disjoint, so binary code equality now forces their exact union of edge sets. The cover fixes all states. The product of merge signs sorts the full item sequence, where selected background pairs are written in increasing order and markers are singletons. Moving a background pair past any whole block has even sign. The remaining permutation of singletons is precisely the role permutation. Consequently $\sigma$ equals the true Pfaffian sign for **every** passing description. Several descriptions may pass because of different prices, all with the correct sign.

Conversely fix a highest-scoring true solution and any order on its $j$ exceptional edges. The actual masks and depths occur in the enumeration. At the price from §4 the offsets recovering its local counts lie in the menus. Every region is the unique scalar winner at its own count. Thus at least one description passes all exact tests for **every such solution and ordering**. The quantifier over all highest-scoring solutions is important for bounding cancellation.

## 6. Summing descriptions exactly enough to decide

This step uses the signed modular filter of PR 2. Encode all integer discrepancies as one integer $Z$ using distinct powers of a base $D_0=2^{N+10}(N+2j+2)^3$, including the code discrepancy. One can use at most $m=(2j)^2+1$ fields. Even for inconsistent descriptions each difference has magnitude below $D_0/2$, since there are at most $4j-1$ regions and each code is below $2^N$. Thus $Z=0$ iff all checks agree, by repeated reduction and division. Put $B_0=(m+1)\lceil\log_2 D_0\rceil+2$. Then $|Z|<2^{B_0}$. For each description write

$$
 Z=Z_0+\sum_i z_i(e_i)+\sum_{e\in M\cap E(H)} z_H(e),\qquad
 \sigma=\sigma_0\prod_i \eta_i(e_i)
$$

where $\eta_i\in\{0,1,-1\}$ includes all local tests. These data were arranged to be edge-local even for inconsistent slot choices.

For each of the first $Q_0=2AB_0+1$ primes $\pi$, compute a skew matrix, summing parallel terms above the diagonal in vertex order. For a background edge use

$$
 X^{c_e}Y^{[z_H(e)]_\pi} R^{w_e},
$$

and for an exceptional edge use

$$
 X^{c_e} R^{w_e}\sum_{i=1}^j u_i\,\eta_i(e)Y^{[z_i(e)]_\pi}.
$$

Take its Pfaffian over characteristic zero and multiply by $\sigma_0Y^{[Z_0]_\pi}$. Extract $R^r u_1\cdots u_j$, sum the coefficients with $Y$ degree divisible by $\pi$ and retain the $X$-score array. Sum those arrays over all descriptions and primes. Only the code exponents were reduced modulo a prime. The exponent of $R$ tests the **original integer red count**.

A no-instance has no surviving matching term. In a yes-instance at the highest attained score, each matching with each ordering contributes at least $Q_0$ from true descriptions and loses at most $AB_0$ from false ones. Each incorrect nonzero discrepancy can be divisible by at most $B_0$ distinct primes. The contribution at that score is strictly positive, regardless of the number of tied matchings. This works even if several prices recover the same matching. Lower coefficients need not count solutions.

Compute the slot extraction by inclusion-exclusion on the $j$ slots and a common marker variable of degree exactly $j$. There are $2^j$ substitutions. After this step there are four polynomial variables including the marker. The degrees are bounded by $C$, $(N+1)(\pi-1)$, $N$ and $N$, respectively. Interpolation on ordinary integer grids and numerical Pfaffians use polynomial bit time in $P,C,\pi$ and the number of substitutions. Numerical Pfaffian elimination can pivot on a nonzero skew pair, record the permutation sign, and use its Schur complement. Each Schur entry is a ratio of minors of the original permuted matrix, so factorial determinant bounds suffice for bit lengths. Exact interpolation has polynomial bit complexity by the product formula for Lagrange numerators and denominators. The prime sieve need only go to $O((Q_0+2)^2)$, for example by bounding the prime powers in the middle binomial coefficient. None of the large unreduced code integers occurs as a polynomial degree.

The case $j=0$ is the ordinary root table with no markers. Run all $0\le j\le k$. The number $A$ has the stated complexity since $h=O(\log^2(N+2))$ and $(\log(N+2))^{O(k)}\le 2^{O(k\log(k+2))}(N+2)^{O(1)}$. The price list has just one factor outside the product over regions. All score ranges, table sizes and vector computations satisfy the stated bounds. Thus the powers of $P$ in (1) and (2) are independent of $j,k,t$. For (2) they can depend on $s$.

For witness recovery try deleting each edge once and retain the deletion if the decision remains positive. Use the original correct gain bounds, since a cycle conformal after deletions was conformal originally. The same decomposition may be used after pruning deleted items. An inclusion-minimal yes-graph is the desired matching. When trying gain lists without a supplied promise certificate, use the union of the decisions over the lists. Every nonzero exact coefficient sum after slot extraction comes from at least one actual matching even if a list was wrong. Equivalently, one may self-reduce a single nonzero evaluation with fixed templates by keeping a summand that stays nonzero after deciding an edge, forcing it if exclusion gives zero. In particular no negative conclusion can be drawn from an arbitrarily truncated prime list.

## 7. The three-gain case needs two prices and no offsets

Suppose the eligible gains of $H$ are in $\{0,\pm a,\pm b,\pm(a+b)\}$ with $0<a<b$ and $b\ne 2a$. Use

$$
 \phi(a)=(1,0),\qquad \phi(b)=(0,1),\qquad\phi(a+b)=(1,1).
$$

For this particular choice use the sharper two-face argument of [hexagon.md](../hexagon.md). Triangles give only the displayed relation or cancellations. Opposite corners of a quadrilateral are nonadjacent, so the smallest face containing them is the cube of at least two independent flips. It is contained in the quadrilateral, hence has dimension two and is the quadrilateral. Opposite sides cancel. Thus this map works even at $b=3a$ where a four-term relation need not be preserved. At $b=2a$ one can instead use the scalar gains divided by $a$, with $D=3$.

**Stronger claim.** At a common supporting price of the relaxation of §4, the actual optimal tuple itself consists of best responses. Each region needs at most **seven** possible vector coordinates. For each coordinate used only the scalar winner need be guessed, by §3.

To prove the first assertion, take the product of the sets of best responses at that price. Between any two elements every subset of the difference cycles stays in the product, since all adjusted gains vanish. Project onto the two summed coordinates. The resulting finite set contains every lattice point of its convex hull. Here is a direct proof covering degenerate cases.

Translate a minimum of $ax+by$ to the origin. From it every nonzero flip towards another element has positive scalar gain and so is coordinatewise nonnegative. A maximum $(U,V)$ is likewise coordinatewise largest. Let $L,H'$ be the extreme values of $x-y$. Every integer point satisfying

$$
 0\le x\le U,\qquad 0\le y\le V,\qquad L\le x-y\le H'
$$

is realizable. Indeed, for $h=x-y\ge0$ use $h$ of the $(1,0)$ flips from the origin towards a witness for $H'$ to realize $(h,0)$. For $h<0$ use $-h$ of the $(0,1)$ flips towards $L$. From $(U,V)$ use $h-(U-V)$ negative vertical flips towards $H'$ when $h\ge U-V$, or $(U-V)-h$ negative horizontal flips towards $L$ otherwise. This constructs both endpoints of the diagonal segment. Between those endpoints the displacement is $(q,q)$ for some $q\ge0$. Take positive diagonal moves or pairs consisting of a positive horizontal and a positive vertical move. If there are $i<q$ positive diagonal moves, each positive axis type occurs at least $q-i$ times. This supplies every intermediate point.

The relaxation's vector $u_{\ast}$ lies in the convex hull of these product totals by the optimal multipliers. As it is integral, it is actually attained. A realizing tuple gives the relaxation optimum at $u_{\ast}$, hence has the same score as $M$. Separability of the adjusted score forces every $M_i$ to be a best response.

For two local best responses, orient their difference cycles from the first to the second. No two changes can coincide unless zero by §4. Opposite changes may cancel, so the total displacement in each of $x$, $y$ and $x-y$ has absolute value at most two. All response vectors thus lie in a three-by-three integer box intersected by a strip of at most three consecutive differences. There are at most seven points, since the diagonal sizes in the full box are $1,2,3,2,1$. Sort these local response coordinates in a fixed order. Replace the offset in each region by a number from one to seven, rejecting unused indices. Look up its scalar winner as before.

This part identifies a useful statement even without a tree decomposition. On a general graph with the same three-gain promise, **every** optimum of an arbitrary linear secondary score at a prescribed pair of coordinates is supported by a two-coordinate price. Take just one region in the duality and hexagon argument. No score isolation is needed for this support conclusion. The open algorithmic issue there is evaluating a best response to such a price. The coordinates can be non-affine in edge indicators, as in [the two-hub obstruction](../unbounded.md). Ordinary weighted matching therefore cannot simply be called on these two prices.

## 8. Why one price and no corrections would fail

Take a two-hub instance with parameter $b+1\ge4$. Its three distinct matching sums are $0,b,b+1$. For the independent illustration, the same scalar menu can be implemented by three parallel paths of odd length between a pair of terminals. In a gadget for cost $d>0$ take $2d-1$ edges and colour just the odd-indexed edges red, indexing from one. For cost zero take a blue edge. A path uses both ends or neither. It charges its stated cost exactly when used. One path must be used and the other interiors match uniquely.

Give the three outcomes secondary scores $0,0,1$, respectively, by labelling a selected edge on the last path. The middle outcome is needed for target $b$, yet it cannot maximize score minus price times cost. Against zero it would require a nonpositive price. Against $b+1$ it would require a price at least one. Assigning $(0,0),(0,1),(1,1)$ instead, the two prices $(2,-1)$ make the middle option uniquely best. This is a diagnostic for a one-price shortcut. The scalar method in §4 retains offsets precisely to handle unsupported intermediate choices.

## 9. Obtaining a budget and an example with arbitrary links

For the original integer question a valid upper bound for the number of exceptional edges follows from ordinary matching. For any rational $q$,

$$
 |M\cap F|\le \max_{N\ \mathrm{perfect}}\big(|N\cap F|-q w(N)\big)+qr
$$

at target $r$. Round down and minimize over a list of prices, including zero. One may use all breakpoints with numerators and denominators of magnitude at most $|V|/2$, and the two outer sentinels $\pm(|V|+1)$. This is the best such scalar bound since each line has an integer slope and intercept in the indicated ranges. Reject targets outside the ordinary extrema first. The upper bound may be much larger than the actual minimum number of exceptional edges. Searching increasing budgets with verified witnesses is safe on positive instances. An unrestricted negative answer requires a valid bound.

Here is a family where the statement genuinely permits many candidate edges, a large exact count and both colours on the background. Start with disjoint alternating cycles of lengths $2b$ and $2(b+1)$ and add arbitrary proposed links among the original vertices. Give a used link a price $L>|V_{\rm old}|/2$ by the odd-path replacement in §8, putting just its first edge in $F$. Each unused link contributes zero and each used link contributes $L$. The background is a collection of cycles with trees attached, of treewidth at most two, with eligible gains among $b,b+1$. To test a residual red target $r_0\in[0,|V_{\rm old}|/2]$ and exactly $j$ used links, ask the **ordinary integer question** at $r=jL+r_0$. This forces $j$ links by division with remainder. The number of proposed links can be quadratic and both $r$ and the gain magnitudes can grow. More generally one may use disjoint copies of the weighted two-hub example realized by odd paths, giving all three gains and a constant-width background. A bag containing both hubs and three successive cycle vertices with a fixed anchor, plus attached bags for each spoke and each path, suffices.

## 10. Remaining barrier

This compresses the choice of up to $k$ exceptional edges to charged endpoint roles and a common price, with no $P^k$ identifier enumeration under (2). It does not supply a low-width background with few exceptions for every graph. Taking $H$ empty leaves half the order many marked edges, and taking $H=G$ can give large width. Moreover, pins from a proof that **some** bounded subset of an unknown solution is sufficient are not automatically a fixed candidate class $F$ of which only that many edges are used. Confusing these two quantifiers would incorrectly imply a general result. The method leaves both high-width response evaluation and recovery without a sparse exceptional interface open.
