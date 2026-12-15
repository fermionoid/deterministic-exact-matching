# Deciding one exact red count in a general graph

> **Research draft · Awaiting independent review**
>
> We are working on [Chao Xu's Problem 1, Deterministic Exact Matching](https://chaoxu.prof/pages/open-problems.html). The uniform deterministic polynomial-time problem remains open. No priority claim is made.

[Solver](decision.py) · [Updating the blue graph and checking negative certificates](learned-cuts.md) · [Endpoint agreement](agreement.md) · [Limits of simultaneous integer projections](joint-counts.md) · [Input generator](decision_cases.py) · [Unit tests](test_decision.py) · [Reproduction](verify_decision.py) · [Bipartite optimizer](span_flow.py)

## 1. What the program decides

Given a loopless undirected graph on $n$ vertices, with individually indexed edges and red subset $R$, decide whether some perfect matching $M$ satisfies $|M\cap R|=r$. Parallel edges are allowed. No graph class, decomposition, bound on gains or bound on $r$ is assumed.

| Invocation | Answers | Guarantee argued here |
| --- | --- | --- |
| `--probe` | `yes`, `no`, `unknown` | Deterministic polynomial time. Every conclusive answer is sound. |
| Default | `yes`, `no` | Complete deterministic decision. The last step may branch exponentially. |

A positive answer includes the indices of an actual matching, checked on the raw input. A negative answer is obtained by elimination or by exhausting the branches. The statistics are a diagnostic record. The combined solver does not export a standalone proof of infeasibility. A [separate exact algorithm](learned-cuts.md) returns a checkable list of vertex sets for a negative answer on the original graph. Its verification can take exponential time.

**The missing step.** After the last reduction, can a residual graph always be decided or further reduced in polynomial time? A proof that the probe never needs `unknown` would suffice. We have no such proof. A graph returning `unknown` would disprove completeness of this particular probe while leaving the underlying question open.

### Try the two modes

From this directory, with Python 3.10 or newer and NetworkX 3.x installed, run

~~~sh
python3 decision_cases.py rare > rare.json
python3 decision.py --probe rare.json
python3 decision_cases.py grid > grid.json
python3 decision.py grid.json
~~~

The [JSON format](../oracle.py) uses `n`, `r` and an array `edges` of triples `[u,v,red]` with zero-based vertices and bits 0 and 1. Edge indices in the result also start at zero. In Python, `solve(instance, exact=False)` selects the probe. A missing `stats.splits` means that the fallback did not open any branches.

| Generator argument | Vertices | Target | Expected | Reason |
| --- | ---: | ---: | --- | --- |
| `rare` | 222 | 58 | Yes | One qualifying matching among 424. |
| `grid` | 486 | 29 | No | One changed row or one changed column is impossible. |
| `stacked` | 7,686 | 217 | No | The same obstruction survives another choice of price. |
| `shifted` | 4,044 | 231 | No | Each vertex contributes a fixed offset even though edge costs change. |
| `crossing` | 4,004 | 227 | No | A missing residue is invisible in the list of price differences. |
| `translated` | 4,446 | 255 | No | The same obstruction requires checking two projected totals. |
| `optional` | 22,812 | 227 | No | Every tested residue occurs, but an extra price can only raise the total. |
| `regular` | 15,920 | 1,799 | No | Pairwise consistency brings the profile count within the limit. |
| `rows` | 22,866 | 227 | No | Four copies share three private columns. |
| `separate` | 164 | 41 | No | A count of 3 or 22 is forced on the grid. |
| `gated` | 174 | 43 | No | The connected grid would need 3 or 23. |
| `periods` | 1,032 | 258 | No | Three bounded counts miss the midpoint. |
| `budget` | 604 | 230 | No | Eight rows need the same seven columns. |
| `two_pools` | 426 | 132 | No | The same selection must meet both capacity bounds. |
| `shutters` | 296 | 106 | No | At this target, all bridges are unavailable. |
| `blocks` | 264 | 43 | No | Exactly one crossing between blocks would be needed. |
| `odd` | 50 | 5 | No | Each odd block contributes an even count. |
| `ring` | 46 | 7 | No | The total displacement cannot be zero modulo 23. |

The large inputs expand small weighted graphs by paths. Their vertex counts alone say little about performance on large, dense inputs.

## 2. How the examples work

Replace an edge of integer cost $c$ by a path of length $2q+1$ with private interior vertices, taking $q\ge\max(0,c-1,-c)$. Its two possible states select all odd positions or all even positions. The former uses both original endpoints, the latter neither. For $c>0$ mark $c$ odd positions red. For $c<0$ mark $-c$ even positions red. This preserves the matching choices bijectively and shifts every total by $\sum_e\max(0,-c_e)$.

**Rare target.** The seven-by-seven board in [the generator](decision_cases.py) has 424 allowed permutations. Summing the seven entries for each of the $7!$ candidates leaves only the identity at weight zero. The shift is 58. The additional path vertices on the zero entries preserve the two states.

**Grid.** Index both sides by the nine cells of a three-by-three square. Each assignment moves from a cell to another in its row or column. Charge zero for changing only the column, one for changing only the row. Each possible move also has a parallel copy costing seven more. A total of 29 requires the number of row changes to be 1 or 8. A permutation preserves the multiset of row indices, so it cannot change exactly one row index. Eight row changes would change precisely one column index, which fails for the same reason. The counts of row changes actually realized without the extra sevens are $0,2,3,4,5,6,7,9$.

**Two further encodings.** In `stacked` each edge gains another option costing 47 more. Ignoring those additions, every total lies between 0 and 72. In that interval only 29 is congruent to 217 modulo 47. In `shifted` a move of base cost $x\in\{0,1\}$ offers $x+7b$ and $x+7(1-b)+45$ for a prescribed bit $b$ at that position. Vertex offsets add a further 22 to every total. The requested unshifted sum is 209. Again only 29 in $[0,72]$ fits, this time modulo 45.

**A modulus missed by price differences.** In `crossing` the same nine cells carry offsets $p_v\in\{0,1\}$ on the two shores, totaling 10. For a move $uv$ put $s=x+p_u+p_v$, where $x$ is its row-change bit. Let $b$ be one if $s\ge2$ and zero otherwise. Offer the two prices $s+7b$ and $s+7(1-b)+47$. A solution at 227 would have

$$x(M)+7j+47h=217,\qquad 0\le x(M),j,h\le9.$$

Here $x(M)$ counts row changes and $j,h$ count the chosen sevens and forty-sevens. The first two terms total at most 72, forcing $h=4$ and $x(M)+7j=29$. The grid argument excludes this.

This example exposed a gap in [the earlier probe](https://github.com/fermionoid/deterministic-exact-matching/blob/7fd465c2074a36465678d904e7aff5a5a8e9144e/research/decision.py). It returned `unknown`. The eight compressed prices are $0,1,9,10,49,50,54,55$. No two differ by 47. Counting the weighted assignments gives 229,376 matchings, of which 1,155 attain 226 and 1,810 attain 228. Among the moduli from 2 through 55, **only 47** separates the target from every attained total. The unit suite checks that last assertion by enumeration. This is why the new probe considers the full range.

In `translated` two endpoints receive offsets of $-2$ and each of the other sixteen vertices receives $+2$. Every matching gains $28$, preserving the obstruction at target $255$. Reducing **individual** edge prices modulo 47 now leaves two candidate totals, 67 and 114. Both must be excluded to use this modulus as a certificate.

**Blocks.** On a twelve-by-twelve board split the indices into four consecutive triples. Staying at the same index costs zero, another index of the same triple costs six, and a change of triple costs one. With only twelve choices the only way to make 43 is seven sixes and one unit. A single change of triple violates balance.

**Odd blocks.** Delete one vertex from each of five copies of the Petersen graph and join its former neighbors to all five vertices of a new stable set. All outside edges are blue. Mark the outer pentagon edges red in each copy, deleting a vertex of the inner star. Each block needs an odd number of outside attachments. There are only five, so every block has exactly one. Restoring the deleted vertex gives a perfect matching of the Petersen graph, which uses either zero or two pentagon edges. This follows directly by listing its six perfect matchings.

**Ring.** Use a bipartite board with indices in $\mathbb Z/23$. The diagonal is blue. Every red move has forward displacement in $\{10,11,12,13\}$. Seven red moves have total displacement between 70 and 91, strictly between consecutive multiples of 23. A permutation has zero total displacement modulo 23. The generator renumbers vertices and reorders edges.

### 2.1 A gap invisible to every residue tested on the whole graph

Start from `crossing` and offer each edge a second copy costing 103 more. The expanded instance `optional` has 22,812 vertices. The target remains 227. There are $229376\cdot 2^9=117440512$ matchings. The unit test checks that **for every modulus from 2 to 158**, the largest compressed price, some actual matching has the target residue. The choice of matching can depend on the modulus. At modulus 47, for instance, a base matching of price 171 with one surcharge gives 274, exactly 47 above the target.

Here is a direct proof of the gap. The base prices are nonnegative. Using zero, one or two surcharges leaves a required base sum of 227, 124 or 21 respectively. Three would already exceed the target. The first case is excluded above. For the other two, let $B$ count the selected moves with $s\ge2$. Recall that $\sum s=x(M)+10$. A copy with the 47 term toggles whether that move pays seven, so $|B-j|\le h$.

* A base sum of 21 forces $h=0$, $x(M)=4$ and $j=1$. Then $B=1$, so $\sum s\le3+8=11$, contradicting 14.
* A base sum of 124 requires $x(M)+7j+47h=114$. If $h=1$, then $x(M)=4$ and $j=9$, so at least eight moves have $s\ge2$, contradicting $\sum s=14$. Otherwise $h=2$, $x(M)=6$ and $j=2$. Then $B\le4$ and $\sum s=16$.

For that last case number cells 0 through 8 in row order, before the vertex permutation in the generator. The two offset lists are $(0,1,0,0,1,1,1,1,1)$ and $(0,0,0,1,1,0,1,0,1)$. The only moves of score $s=3$ are $1\to4$, $5\to8$, $6\to3$ and $7\to4$. At most three can be taken. With $B\le4$, the sum reaches 16 only with three threes, one two and five ones. Thus $5\to8$ and $6\to3$ are forced. Cell 0 must go to 6, consuming the unique two, and cell 2 must go to 5. Now cell 4 has no option. Its row destinations 3 and 5 are taken and its column destinations 1 and 7 would cost another two.

The [previous version](https://github.com/fermionoid/deterministic-exact-matching/blob/0f845f3b5074cff65c29db69419c3018af24d4fc/research/decision.py) returned `unknown` here. Section 4.1 explains how to retain the direction of a price change.

### 2.2 A missing weight on a sparse regular graph

The generator `regular` forms the union of four edge-disjoint permutations of order 14, then puts an integer from 0 to 299 at each occupied position. It uses a fixed seed. The 56 prices include 0 and 1 and have maximum 292. The small board has 7,512 perfect matchings and 1,154 distinct totals from 1,178 to 2,826. Eight matchings have price 1,798 and ten have price 1,800. **None has price 1,799.** The reference recurrence for a row set in its fixed order and remaining columns $C$ is

$$P(C)=\sum_{j\in C:\,ij\text{ allowed}} z^{w_{ij}} P(C\setminus\{j\}),\qquad i=14-|C|,\quad P(\varnothing)=1.$$

This recurrence independently specifies the counts in the example. It has exponentially many possible states as the order grows. Every modulus between 2 and 292 has some actual matching with the target residue.

After expansion this gives 15,920 vertices and 15,948 edges. The [previous probe](https://github.com/fermionoid/deterministic-exact-matching/blob/f49c0a80ccfd126bf99710120c5a88822254138b/research/decision.py) returned `unknown` on this literal input despite 58,341 joint projections. The smallest number of target profiles in its initial endpoint tests was 1,705. Section 4 adds compatibility checks between pairs of vertices. In our run the count dropped to 681, within the same limit of $29^2=841$. All 681 matching tests failed. This is one finite comparison. Pairing alone gives no general bound on the number of profiles.

**Replacing parallel prices with distinct vertices.** In `rows` replace each row of the board in `optional` by four copies adjacent to three new private columns at cost zero. For every old neighbor, assign its four prices to the four copies, one per copy. Exactly one copy must go outside. Every old perfect matching now has $(3!)^9$ completions of the same cost. There are no parallel edges between any row copy and any column. The analogous three-copy example uses both base prices and a surcharge on just one of them. The unit suite compares the full cost tables after shrinking each gadget to one vertex.

## 3. Matching-preserving operations

Work with a residual graph $H=(V,E)$, nonnegative integer costs $w$, and the remaining target $t$. Each current edge carries a list of original edges to emit if it is chosen. Equal-cost parallel edges may be merged by keeping one witness. Whenever the algorithm requires an ordinary minimum-cost perfect matching, it uses the Hungarian algorithm on bipartite graphs and a maximum-cardinality weighted matching on other graphs, negating the optimization costs and checking coverage. In a single optimization, keep the best parallel copy for its scalar objective.

* Odd order, an isolated vertex, or failure of an ordinary matching test rules out a completion. An edge forced by a degree-one vertex is paid for and removed with its endpoints. When a vertex has just one neighbor but several possible edge costs, its neighbor cannot match anyone else.
* On a maximal odd path with distinct endpoints and degree-two interior, charge the odd-position set to its new edge. Assign the even-position set to every alternative edge at one designated endpoint. Exactly one of these choices pays for the path. Marking a common endpoint for several such paths works independently for each path.
* At a vertex $v$ with two neighbors $a,b$, merge $a,b$ into one site and remove $v$. Any selected exit on the $a$ side is combined with a choice of $vb$, and conversely. Discard edges between $a,b$. All choices are reversible.
* Suppose an odd set $X$ is crossed once in every perfect matching. For a possible entrance at $v\in X$, tabulate the matching costs inside $X-\{v\}$ and one completion per cost. Contract $X$ and give the crossing edge one copy per cost, adding that cost and its witness. The unique crossing proves the equivalence. A subset recurrence suffices because we only do this for $|X|\le 2\,\mathrm{bitlength}(|V|)+1$.

For the last operation, one way to find $X$ is to delete one or two vertices and find a component $C$ of the remainder. If $C$ is odd take $X=C$. If $C$ is even bring one deleted vertex into $X$. In both cases two vertices cover all crossing edges, so a matching crosses at most twice, and parity gives exactly one. For a disconnected even component one may instead leave one of its vertices outside the shore. Another search considers vertices exposable after deleting one vertex. For components proposed by this search the implementation explicitly verifies a maximum crossing count of one. Completeness of either search for shores is unnecessary.

On a bipartite graph, fix an assignment and identify each column with its assigned row. Direct each edge from its row to the row of its column. Delete one vertex $j$ of this digraph. If $S$ is a sink strongly connected component of what remains, the rows in $S$ can use only the $|S|+1$ columns of $S\cup\{j\}$. Every matching uses $|S|$ of them and leaves just one to be matched from outside. Together these rows and columns give a shore with exactly one crossing. A source component gives the same test with rows and columns exchanged. The size limit still applies.

## 4. Arithmetic and endpoint checks

Compute the extreme totals and reject a target outside the interval. The symmetric difference of the two extreme matchings splits into alternating cycles, including two-edge cycles of parallel copies. Any subset can be switched. A subset-sum table on their gains can produce a witness. A miss here only means these two matchings did not suffice.

Choose integer potentials $p_v$ by solving $p_u+p_v=2w_e$ on a spanning forest and, where possible, one odd chord per component. Tree propagation gives signed copies of the root plus even constants, so the coefficient of the root on an odd chord is $\pm2$ with even right hand side. Define

$$x_e=2w_e-p_u-p_v,\qquad T=2t-\sum_v p_v.$$

We have $\sum_{e\in M}x_e=T$ in any solution. Thus the gcd of the $x_e$ must divide $T$. For gcd zero we require $T=0$.

**Grouping by adjusted cost.** For a nonzero signed value $a$ let $V_a$ be the vertices incident to edges of adjusted cost $a$. No matching uses more than $\lfloor |V_a|/2\rfloor$ of these edges. In a bipartite graph use the smaller number of incident vertices on either side. Denote this bound by $U_a$. Test whether $T$ belongs to

$$\left\{\sum_a a j_a:0\le j_a\le U_a,\ j_a\in\mathbb Z\right\}.$$

A one-dimensional sumset table tracks the total regardless of how many different costs occur. The smallest possible sum is the sum of the negative contributions $a U_a$, so signed entries need no extra dimension. The implementation uses a highest-degree vertex to start the forest in each component for this test. This choice affects the strength of the bound only.

For a complementary construction, start with an all-zero assignment when one exists on a bipartite graph. Contract its pairs. Use arcs for positive edges, from each row to the row assigned to that edge's column. Repeatedly pick a remaining row and find a shortest directed cycle through it, measured in edges. If there is no such cycle, discard that row from consideration. Otherwise record the cycle and remove its vertices. Switching any subset gives a genuine assignment.

The [joint projection argument](joint-counts.md) gives a family on which the two bounds agree for all targets, even though a fixed number of additional linear counts cannot expose an impossible midpoint by the convex hull and lattice test alone. In general the two bounds can differ.

**Endpoint choices.** Use either $(w,t)$ or $(x,T)$. Split each edge cost into two integer charges, one for each endpoint. The code tries several orientations. At a vertex, list the distinct charges offered by its incident edges. An actual matching chooses one charge per vertex with the required total.

Take two vertices $u,v$ and a proposed pair of charges $a,b$. Keep the pair if an edge between them offers precisely those charges, or if $u$ and $v$ can each choose a different neighbor outside the pair with their respective charges. In the second test the two outside neighbor lists must be nonempty and their union must have size at least two. These are the only two ways the proposed choices can appear in a matching.

Partition the vertices into pairs and singletons. The implementation favors pairs with a large proportion of incompatible choices by a maximum-weight matching on an auxiliary graph. Any partition is sound. For each group list the retained assignments along with their local sums. Preserve repeated sums coming from different assignments. A suffix sumset table counts the surviving profiles up to a cap of $(|V|+1)^2$ plus one. An empty table proves impossibility.

If the count is within the cap, enumerate these profiles. For each one keep exactly the edges meeting its prescribed charge at **both** ends. Every perfect matching in this graph works, and every solution occurs in some such graph. If the count exceeds the cap, traverse the viable prefix sums to remove charges with no completion. In this case a successful sum alone gives no witness. The two endpoints might have made inconsistent choices.

**Residue layers.** Replacing all costs by their nonnegative residues modulo $d$ preserves every matching total modulo $d$. Compute the exact minimum and maximum of the new totals. A required layer is an integer in this interval congruent to the current target. The absence of such a layer is conclusive. We consider every modulus from 2 through the largest current edge price. Larger moduli leave the nonnegative prices unchanged. If any already certified matching total has the required residue, the modulus cannot disprove existence and can be skipped. For each remaining modulus we try the compatible layers until one survives or all have been excluded. When a modulus has a single layer we may continue reducing from it. We follow just one such chain. The largest edge price decreases strictly at each step.

We call the probe on the relabeled instances with further modular calls and Pfaffian tests disabled. Failure of every possible layer for one modulus proves a negative answer. A matching in a projected layer alone cannot be used as an original witness. This matters when parallel prices coalesce. The number of projected calls, including the single chain, is polynomial.

### 4.1 Moving to cheaper parallel copies

An ordinary residue calculation also permits higher totals with the correct residue. In `optional` the unsurcharged graph attains 330, which is congruent to 227 modulo 103. Paying a nonnegative surcharge cannot take 330 down to 227.

Keep a set $T$ of possible totals, initially $\{t\}$. At a stage choose a positive price difference $d>1$ between parallel edges. Group edges by unordered endpoint pair and price modulo $d$, retaining the cheapest edge in each group. This produces one new graph shared by all current totals. It has strictly fewer edges. We prefer the choice minimizing the largest retained price, then the number of remaining edges, then the larger difference. None of these preferences is needed for soundness.

Let $l,h$ be the minimum and maximum matching prices in the new graph. Replace $T$ by

$$\bigcup_{y\in T}\{s\in[l,\min(h,y)]\cap\mathbb Z:s\equiv y\pmod d\}.$$

Any old matching maps to a matching on the same endpoints. Its price decreases by a nonnegative multiple of $d$, proving this necessary condition. In particular, the upper endpoint $y$ in the test is essential to the improvement over plain congruence.

For every new total run the probe with the cheaper-copy sequence disabled. Delete totals it proves impossible. If none remain, reject. When the probe constructs a matching, each selected representative remembers all the original choices it replaced across the stages. Run a sumset calculation over these groups, picking one price per matched pair. A hit at the original target lifts to a genuine matching because the endpoints do not change. Failure to lift a particular matching leaves its total in the table.

Continue on the common reduced graph. The number of stages is at most the initial edge count, with at most $t+1$ candidate totals in any stage. The table merges equal totals, so the proof does not multiply the number of candidates over the stages. An inner probe may still test residues, but those projected calls disable both further modular calls and cheaper-copy stages.

For `optional` the first collapse uses $d=103$ and leaves just 124 and 227 after the extreme bounds. The probe eliminates both. The same mechanism allows the extra option to be present on only a subset of edges.

### 4.2 Checking whether the endpoints can agree

For a fixed exact target give each vertex a menu of incident edges and a charge on each choice as in Section 4. Order the ends of each edge. Give the first end a unit at the edge's coordinate and the second end a negative unit there. Let $D$ be the sum of units in a selection of one entry per menu. At $D=0$ every chosen edge has been selected by both endpoints. The [pricing algorithm](agreement.py) minimizes $p\cdot D$ for a fixed price vector $p$ over all selections with exactly the required charge. It uses a one-dimensional table of attainable charges. A positive minimum rules out every solution. Otherwise we may add the minimizing discrepancy to $p$ and try again.

For assignments a row chooses a column and we price excess demand on each column. Try an ordinary matching at the selected row costs. If that fails we can obtain a set of columns with too many requesting rows. Repeat the minimization using this set's indicator to test **every** exact-cost profile. The program tries both orientations and allows six further price updates per table. An inconclusive test allows the next stage to proceed.

The [proof and limits](agreement.md) explain why this finds the missing count in `budget`, why a bounded-size integer separating vector can be found in polynomially many rounds, and how two inconsistent selections can cancel each other's discrepancies even when there is no actual solution.

## 5. The alternating walk test

Let $B$ be a reference perfect matching of $m$ edges, of cost $b$. Let $\bar v$ denote the mate of $v$ in $B$. For every edge $e=uv$ outside $B$, make an arc $u\to\bar v$ carrying the pair of costs $(w_e,w_{v\bar v})$ and the analogous arc with $u,v$ exchanged. Parallel identities are retained, so the second cost is always that of the particular edge of $B$.

A solution $M$ gives alternating cycles in $M\triangle B$. Traverse each by taking an edge of $M$ followed by an edge of $B$. This gives a collection of closed walks of total length at most $m$. If its accumulated pair is $(a,c)$ then

$$a\le t,\qquad c\le b,\qquad a-c=t-b.$$

The first inequality counts added edges of $M$, the second counts removed edges of $B$. In particular, the argument works on nonbipartite graphs and requires no sign condition on the gain of a walk.

**Relaxation.** Permit repeated edges and vertices. Compute the attainable pairs for one closed walk of each positive length through $m$ by extending walks from each starting vertex. Record the input edge of the last arc. Every used edge can be put last by rotating the walk. Discard pairs beyond the two budgets, since their coordinates cannot decrease.

Let $D_j$ be the set of pairs from arbitrary collections of total length at most $j$. Start with $D_0=\{(0,0)\}$. Include $D_{j-1}$ and combine $D_{j-i}$ with any pair attainable on one closed walk of length $i$. When the same pair occurs at different lengths, its shortest length suffices for the unmarked remainder. This step deliberately allows arbitrary repetition.

Reject if $D_m$ contains no pair of the required difference. For an edge outside $B$, test every recorded pair $(a,c)$ ending on that edge at length $i$. In $D_{m-i}$ the remainder must have difference $t-b-(a-c)$. Among all pairs of that difference only the minimum second coordinate matters. If it is at most $b-c$, the first-coordinate budget follows from the required difference. Discard an edge if none of its tests pass. The implementation tries both extreme matchings as references.

This is a one-way check. For example, in a disjoint union of a four-cycle and a ten-cycle, color one alternating choice red and the other blue in each. From the blue matching a walk can traverse the smaller cycle twice for a count of four. The only actual totals are $0,2,5,7$.

### 5.1 Applying the walk test after a change of potentials

A graph with only zero and one on its edges may have a large obstruction that is invisible to edgewise reduction modulo any integer. Use the adjusted costs from Section 4 and write $c_e=x_e/2$, $s=T/2$ when integral. Let $D=\max_e |c_e|$. For $D\ge2$, replace $c_e$ by its representative $a_e$ modulo $D$ in

$$[-\lfloor D/2\rfloor,\lceil D/2\rceil-1].$$

Compute the minimum $l$ and maximum $h$ of $a(M)$ and keep every integer in $[l,h]$ congruent to $s$ modulo $D$. A single original solution must land in one of those layers.

From a matching realizing $l$, test all retained layers by the alternating walk construction with signed step $a_e-a_{v\bar v}$. Keep the total length bound of $m$, dropping the two separate price budgets. The possible gains lie between $\pm m(\max_e a_e-\min_e a_e)$, so all partial gains fit in a polynomial bit table. Compute the gains of single closed walks by length and then of arbitrary collections by the same length recurrence as in Section 5. Repeat from a matching realizing $h$. Eliminate a layer if either reference excludes it. If an extreme itself fits the residue, we may stop this particular negative test early. Only a matching of the original cost is accepted. This argument uses no bipartition.

**Two small examples.** In `separate` the first board has 25 rows and 25 columns indexed by $\mathbb Z_5^2$. A red move adds $(\pm1,0)$ and a blue move adds $(0,\pm1)$. Neither 3 red nor 3 blue moves are possible. Their signed displacements in that coordinate would be an odd integer of magnitude at most three, which cannot vanish modulo five. A second board has 19 groups of three. It allows blue moves inside each group and red moves to the next, cyclically. The red count there is a multiple of 19 by balance. Hence a total of 41 requires 3 or 22 on the first board. Both fail.

In `gated` duplicate the cell $(0,0)$ on both sides. For the 26 rows, there are now two positions at that cell. Give the two destination columns and one extra column a common entrance, and add one extra row that can only go to this entrance in blue. A move to the entrance, paying its indicated color, may use one of those three destination columns or feed the first of 20 successive groups of three. Each group can stay in blue or move to the next in red. The last group moves to the destination columns. All indicated blocks are complete.

Every group passes on the same number $j$ of arrivals. The 26 grid rows pay $x$ red edges and the groups pay $20j$. Exactly two grid rows feed the entrance, since the three original destinations receive $j$ edges from the last group and the extra row always feeds the entrance. Thus the grid moves still preserve the coordinate multisets. At total 43, $x$ would be 3 or 23. The displacement argument again excludes both. The graph is connected. We check actual matchings at 42 and 44.

For the two inputs in [the generator](decision_cases.py), the computed $D$ is 19 and 20 respectively. Relative to the new minimum, the layers are $\{3,22\}$ and $\{3,23\}$. The walk test from the minimum excludes the first layer and the one from the maximum excludes the second. Both examples are literal binary inputs, with no subdivision needed. The [earlier version](https://github.com/fermionoid/deterministic-exact-matching/blob/a058617d1312a94eafc6d63efe9b8e3f62a2f462/research/decision.py) returned `unknown` on both, after 23,036 and 24,555 joint projections respectively.

### 5.2 Reusing failed completions

After the walk checks the combined probe can make a bounded call to [the cut-based procedure](learned-cuts.md). It learns inequalities from the inability to complete a selected set of positive edges with zero-cost edges. A table for the target also identifies zero-cost edges that no surviving selection can use. The call is restricted to the main graph, with at most $\min(32,|V|+1)$ trials and $\min(4096,(|V|+1)^2)$ states in a table layer. We check a conclusive result on the residual graph, translating a positive witness back to the input indices. An inconclusive result leaves the main calculation unchanged.

## 6. A positive test using the Pfaffian

Index vertices in a fixed order. Make a skew-symmetric matrix $A(z)$ with upper entries $\sum_{e=uv} f_e z^{w_e}$ for $u<v$. Over an odd prime field the Pfaffian expansion gives

$$[z^t]\operatorname{pf} A(z)=
\sum_{M:\, w(M)=t}\operatorname{sgn}(M)\prod_{e\in M}f_e.$$

A nonzero answer proves existence. The solver tries fixed integer factors, starting with all ones, then factors depending on edge indices and on membership in the extreme matchings. It also tries forcing a single edge at the all-ones point. Forcing an edge means testing its complementary minor at the reduced target, as in differentiating with respect to that edge's factor.

For the first two choices of factors we interpolate the full polynomial by forward differences through the actual maximum total. Every index with a nonzero coefficient is attainable. These additional totals let us skip modular tests in Section 4. For a single coefficient we can also interpolate through degree $\lfloor\frac12\sum_v\max_{e\ni v}w_e\rfloor$, an upper bound by double counting. At each point, simultaneous row and column swaps bring a nonzero first pivot into position, changing the Pfaffian sign per swap. For pivot $a=A_{12}$ the trailing update at $i,j>2$ is

$$A_{ij}\ \longleftarrow\ A_{ij}-(A_{1i}A_{2j}-A_{1j}A_{2i})/a.$$

It clears the first two couplings by determinant-one operations on both axes. Their block contributes the factor $a$. If the first active row is zero the Pfaffian vanishes.

When a coefficient is nonzero, expansion at any vertex has at least one nonzero summand. Find the corresponding edge by the same test on the remaining vertices, fix it and continue. A zero can come from cancellation or reduction modulo the prime. This stage never rejects on that basis. See the [interior example](interior.md) for cancellation even with additional weights.

## 7. Joint integer projections and pinned edges

Assign each edge an additional integer $b_e$, called a tag. We use a few families of tags, including integer quotients of raw and adjusted costs and indicators from the extreme matchings. A single solution must have **one common integer tag sum** $j$. Checking different edges with different choices of $j$ can be too weak.

Let $K$ be the convex hull of all pairs $(w(M),b(M))$. Find lower and upper bounds on $j$ at primary value $t$ by ordinary optimization. To minimize $b$ on this slice, take the two extreme primary points, breaking ties towards smaller $b$. For a lower trial segment with endpoints $(l,u),(h,v)$, minimize

$$(h-l)b(M)-(v-u)w(M).$$

If no point is strictly below the line, interpolate on the segment and round up. Otherwise use the new point on the appropriate side of $t$ and repeat. The endpoints stay on the lower hull. Outside the current interval the lower hull lies at least as high as the extrapolated chord by convexity. A strict improvement is therefore inside the interval and decreases its integer length. If any optimization encounters a matching of primary total $t$, it already supplies a witness. Apply the same procedure to $-b$ for the other bound.

**Lattice restriction.** Compute potentials $p$ for $w$ as before, and $q$ for $b$. If $(t,j)$ is realized, the pair

$$(2t-\sum_v p_v,\ 2j-\sum_v q_v)$$

is in the integer span of the edge vectors $(2w_e-p_u-p_v,2b_e-q_u-q_v)$. To check membership, combine the vectors by the extended Euclidean algorithm into a pair $(g,h)$ whose first coordinate is the positive gcd of all first coordinates. Subtract multiples of this vector to make all other generators vertical. The required first coordinate fixes the multiple of $(g,h)$, and the remaining second coordinate must be divisible by the gcd of the vertical entries. When all first coordinates vanish only the vertical check and a zero first coordinate are required. This gives a necessary lattice test. It does not assert that all lattice points in $K$ are attained.

**Common tag test.** For an edge $e$ that is provisionally required, delete its two endpoints, subtract $w_e$ and perform the same tests there. Add $b_e$ back to the possible tag sums. For each surviving $j$ on the whole graph, form $G_j$ from precisely those edges still permitting that $j$. Every solution lies in its own $G_j$ in full. Apply the interval, lattice and endpoint checks there, preserving the prescribed tag when testing its projection. Any actual matching found of primary weight $t$ is enough to accept. Remove edges excluded in every surviving graph, or reject if none survives. Tags on an individual pinned problem may also be chosen afresh.

## 8. Running time and the open point

In the probe, every restart of the outer loop either removes vertices or deletes edges without adding vertices. A current vertex stands for a block of original vertices. A current edge carries a matching covering its two blocks, so its cost stays between zero and $n/2$. Deduplication leaves polynomially many edges. The same size bound applies in a modular call because taking nonnegative residues only decreases each stored price. The logarithmic shore limit gives polynomially many subsets per local recurrence. The forest potentials, tags, and all table ranges have polynomial magnitude on binary inputs. The gcd computations have polynomial bit length. The field prime is chosen above $n^2+|E_{\rm input}|+1$, with a fixed larger prime used on small inputs. A prime of polynomial magnitude suffices and trial division here takes polynomial time.

An auxiliary tag is handled in a polynomial number of matching optimizations. The number of tags is polynomial. The residual label tests have one chain with a polynomial number of calls per step, and no further such chains are started in those calls. The walk tables and all ordinary matching operations are polynomial. Together these arguments give a polynomial bound for the probe, with potentially large exponents. There is no parameter promise.

In exact mode an unresolved node picks a remaining vertex and tries each incident edge. Every solution uses one of them, and each branch removes both endpoints. This proves termination and completeness. **The number of search nodes is the unresolved issue.** The branch test in [the unit suite](test_decision.py) deliberately forces an undecided first call to check the fallback separately.

## 9. Reproduction

Run with assertions enabled in this directory.

~~~sh
python3 -B -m unittest -v test_decision
python3 -B verify_decision.py
python3 -B verify_decision.py --family verify_six --start 0 --stop 128
python3 -B verify_decision.py --full
~~~

The default verifier is a short sample. The full run includes separate tests of the filters on small weighted graphs. Its reference oracle pairs the first remaining vertex recursively. For expanded inputs the oracle uses the small weighted description before subdivision, with the shift from Section 2. Seeds in the verifier specify test data only.

| Main comparison | Graph inputs | Targets | Yes | No |
| --- | ---: | ---: | ---: | ---: |
| All four-vertex inputs, each pair absent, blue, red or both | 4,096 | 12,288 | 8,103 | 4,185 |
| All colorings of the complete graph on six vertices | 32,768 | 131,072 | 114,626 | 16,446 |
| Seeded general graphs, including parallel edges | 1,800 | 9,066 | 5,998 | 3,068 |
| Expanded signed graphs | 360 | 360 | 91 | 269 |
| Independent choices, removed diagonal entries and block examples | 645 | 645 | 1 | 644 |
| **Total** | **39,669** | **153,431** | **128,819** | **24,612** |

The probe alone resolved these queries in our run. All returned matchings were checked on the actual inputs. Additional checks compared 3,065 Pfaffian coefficients to signed enumeration and 6,616 bounds to explicit pairs of points. The walk filter retained all 275,306 tested edge occurrences in solutions and rejected 5,792 examples by modular displacement. The 74 tests with family names starting with `digits_` also ruled out their targets without branching. They include the two regression cases for modulus 47 and eight with optional surcharges. As a standalone test, Section 4.1 was also run on 3,135 targets in 200 weighted multigraphs. It produced 2,121 verified witnesses, 679 correct exclusions and 335 undecided results. Those 335 refer to that one test in isolation. The `residual` group separately exercises the regular board and both expanded-row inputs. The comparisons were written within this project and cover only the stated inputs.

On 110 shuffled ring graphs, the first pair of bounds in Section 4 settled all 3,981 target tests, giving 2,425 verified matchings and 1,556 correct exclusions. We separately checked 560 projection witnesses in [the joint projection study](joint-counts.md#7-reproduction). These are additional tests, outside the main table. In the `signed_projection` group the signed walk tables retained all 16,904 tested gains. The centered test by itself gave 760 positive results and 1,234 exclusions and left 6,971 undecided. The `torus` group checked both gaps from Section 5.1 and four neighboring targets.
