# Certifying an exact red count by updating the blue graph

> **Research draft · Awaiting independent review**
>
> This is a direct approach to [Chao Xu's Deterministic Exact Matching problem](https://chaoxu.prof/pages/open-problems.html). The procedure applies to arbitrary undirected graphs. It is complete in unrestricted mode. **The first table can already have exponential width.** Section 7.1 gives an explicit example. No priority claim is made.

[Solver and verifier](learned_cuts.py) · [Inputs](decision_cases.py) · [Unit tests](test_learned.py) · [Comparisons](verify_learned.py) · [Earlier algorithm](decision.md)

## 1. Why update the graph?

Choose the red edges first. A failure to pair the remaining vertices in blue gives a restriction on the next red choice. The restriction may apply to many choices at once. Conversely, combining all remaining red choices can reveal blue edges that none of them leaves available. We can then remove these blue edges **for the current target**. Even a short list of removals can change which vertex sets have odd components.

We give a family on $7m+2$ vertices, $m=4k+2$, exhibiting an exponential difference between two types of certificate.

* On the original graph, a proof by the inequalities and congruences specified in Section 6 needs at least $\binom{m}{m/2}$ inequalities. This lower bound includes arbitrary linear inequalities in the red indicators valid for all perfect matchings and the component parity tests defined below.
* Two rounds of blue edge deletion, together with vertex constraints and one subsequent parity test, give a proof with $O(m)$ records and polynomial verification time. For $m=42$ the lower bound is **538,257,874,440**. Our run used 88 records, a maximum of 84 states at any step of a table, and one attempt to complete a red choice in blue.

This compares two precisely defined methods of ruling out red selections. It is not a lower bound for the original problem. The example is designed to show why an inequality that becomes valid only after using the target is useful.

### Try the verifier

Run from this directory with Python 3.10+ and NetworkX 3.x.

~~~sh
python3 decision_cases.py shutters > graph.json
python3 learned_cuts.py --bounded graph.json > proof.json
python3 learned_cuts.py graph.json --verify proof.json
~~~

We include [the resulting certificate](proof_shutters.json) and [a shortened two-record certificate for the other input](proof_two_pools.json). To check either one directly, use the following commands. They disable installed site packages.

~~~sh
python3 -S decision_cases.py shutters > graph.json
python3 -S learned_cuts.py graph.json --verify proof_shutters.json
python3 -S decision_cases.py two_pools > pools.json
python3 -S learned_cuts.py pools.json --verify proof_two_pools.json
~~~
 Omit `--bounded` for the complete search. A bounded run can return `unknown`, which does not verify. A positive answer consists of input edge indices. For a negative answer the verifier reconstructs inequalities from vertex lists and replays the tables. It needs no matching oracle, does not trust the statistics and can be run with the Python standard library alone. The solver and verifier share table code. Section 8 describes separate checks of those transitions.

## 2. Red choices and necessary inequalities

Write $H$ for the current blue graph. All vertices remain present. Give each red edge $e$ a bit $x_e$ and let $d_x(v)=\sum_{e\ni v}x_e$ and $d_x(S)=\sum_{v\in S}d_x(v)$. We seek $\sum_e x_e=t$. The implementation can also take positive integer weights on the selected edges and use their sum instead. Blue edges have cost zero.

For a vertex set $U$ let $W=N_H(U)\setminus U$ and let $\mathcal C$ be the connected components of $H[U]$. Write $o_H(U)$ for the number of odd components. The following restrictions use only the current graph.

| Record | Required condition |
| --- | --- |
| `star` on a vertex $v$ | $d_x(v)\le1$ |
| `odd` on a set $U$ | $d_x(W)-d_x(U)\le \lvert W\rvert-o_H(U)$ |
| `boundary` on a set $U$ | $d_x(W)+\sum_{C\in\mathcal C}((\lvert C\rvert-d_x(C))\bmod 2)\le \lvert W\rvert$ |

**Validity.** In a genuine solution the red bits form a matching. Exactly $|C|-d_x(C)$ vertices in $C$ have to use blue. If this number is odd, at least one of them must use an edge to $W$. Different components need different available vertices there. This proves the boundary rule. The odd rule follows because each initially odd component still needs a blue exit unless it contains at least one red endpoint. We can use the weaker linear test even if there are many components to track.

## 3. Finding a restriction that removes a failed choice

If $d_x(v)>1$ keep the star rule. Otherwise the red edges are disjoint. Let $R$ be the vertices they leave uncovered. Try an ordinary maximum matching in $H[R]$. If it covers $R$, the two matchings together are a witness.

If it fails, take a barrier $B\subseteq R$ for which $H[R\setminus B]$ has more than $|B|$ odd components. If $H[R]$ already has any odd component use $B=\varnothing$. In general, find the vertices $D$ exposable by a maximum matching. A vertex belongs to $D$ exactly when deleting it preserves the matching number. The [Edmonds–Gallai theorem, Theorem 2 in the MIT notes](https://math.mit.edu/~goemans/18438F09/lec3.pdf#page=2) permits $B=(N_H(D)\cap R)\setminus D$.

Let $U$ be the union of the odd components. Then $d_x(U)=0$, and every uncovered outside neighbor lies in $B$. Consequently

$$|W|-d_x(W)\le |B|<o_H(U).$$

Both restrictions on $U$ fail. This also proves sufficiency of the star and odd inequalities taken over all sets, independently of how the algorithm finds them.

**Enlarging the pieces.** We can add a red-covered vertex to one of these components if it touches just that component among the current pieces and has no blue neighbor in the unused even components of $H[R\setminus B]$. Such additions, checked sequentially, never join two pieces. They preserve the odd number of uncovered vertices in each piece and create no new uncovered outside neighbor away from $B$. Use the boundary rule on the enlarged union. It still excludes the candidate. It may exclude many other candidates that cover different vertices.

**Bipartite shortcut.** When $H$ is bipartite, start at an exposed row of $H[R]$ and follow blue edges to columns and matched edges back. All reached columns are matched. For the reached rows $A$ we have $|N_H(A)\cap R|<|A|$. Put $W=N_H(A)$, including covered columns. Enlarge $A$ by all rows with their whole blue neighborhood in $W$. Its new uncovered count is at least the old one. Since these rows are independent in $H$, the odd rule is exactly the resulting capacity bound. The code does this from both sides.

## 4. The table and its support calculation

A two-vertex component of the **initial** blue graph must use its blue edge or leave both ends for red. When each end has a unique red option, their two red bits agree. Take the transitive closure of these equalities, including cases where the two bits were the same to begin with. An item is one resulting class of bits with cost equal to the sum of its edge costs. This also compresses red edges on an alternating path. These classes are fixed throughout the calculation.

**Keeping previously discovered information.** At a given stage the current restrictions are fixed. A linear inequality $\sum_j a_j x_j\le h$ on the items can use only nonnegative payments by replacing each negative term by $(-a_j)(1-x_j)$ and increasing the budget by $-a_j$. A boundary rule also pays the number of set bits in a mask at the end. Each component starts with its original parity. Selecting an item flips the bits of the components where it has an odd number of endpoints. Constant bits can be paid in advance.

Process the items in a fixed order. For each prefix store its cost so far, the remaining budgets of open rules, and their current parity masks. For a budget clip any excess above the largest payment still possible, using the sum of remaining linear payments and the total number of mask bits as an upper bound. Once the last item of a rule has been processed, charge the mask, check the budget and forget that rule. Untouched rules have just their initial state. Keep the same state only once, with one predecessor or representative subset for reconstruction. These data determine exactly which suffixes are admissible.

**All blue edges at once.** For a partial selection let $A$ be the set of blue edges with neither endpoint touched. At each state retain the **union** of $A$ over all partial selections giving that state. Initially it is the current blue edge set. Skipping an item leaves the set alone. Taking it removes all blue edges incident to the item. When two paths coalesce, take the union. This is exact because deleting a fixed set distributes over union, and all suffix continuations from the same state are shared.

At the end keep only the states of the required cost satisfying every rule. If none remain, reject. Otherwise delete any blue edge missing from the resulting union. Every true matching surviving so far would give an admissible red choice leaving all its blue edges available, proving safety. The record `sweep` tells the verifier to compute these deletions from the preceding restrictions. The bit sets contain individual possibilities. Their union need not be jointly attainable.

Start with disjoint groups of star restrictions. Add the singleton odd rule for any vertex with no remaining blue neighbor, requiring a red incidence. After a successful deletion rebuild the table. When nothing more is removed try the stored representative and apply Section 3. Every restriction continues to be used in the form in which it was first proved.

### 4.1 Completeness and running time

If there are $g$ items, at most $2^g$ different representatives can fail. Each failure adds a restriction violated by that representative. There are at most $|E|$ successful deletion rounds. Thus the procedure terminates. A passed matching check constructs the requested matching, and an empty table excludes it.

For one table let $w$ be the maximum number of states in one layer. Construction takes $w$ times a polynomial in the current description length. One upper bound for $w$ is $t+1$ times the maximum, over prefixes, of the product of $(h_i+1)2^{b_i}$ over open rules. Here $h_i$ is the initial nonnegative budget after adjusting signs, and $b_i$ is the number of variable parity bits in that rule. Negative budgets give immediate contradictions. This estimate assumes a nonnegative target. The implementation keeps disconnected sets of restrictions consecutive so their state counts need not multiply.

With `--bounded`, the default limits are $(g+1)^2$ trials and $(|V|+1)^2$ states per layer. These are algorithmic limits. There is no proof they suffice. The general [combined probe](decision.py) uses a smaller bounded call on its reduced input. The standalone program can record a certificate on the original instance.

## 5. The 426-vertex example

The [previous implementation](https://github.com/fermionoid/deterministic-exact-matching/blob/540a5aad765a6b01459ceb766ed7e7257d957645/research/decision.py) returned `unknown` at **132**, after 20,904 projections. The present procedure took two failed candidates, and at most 96 states in any layer, to rule it out. It returned matchings at 131 and 133.

The small description uses 31 rows and 31 columns. Nine reserve rows may use any column at cost zero. The remaining 22 rows have a private column at a positive price and free access to one of two disjoint pools of reserve columns.

| Group | Prices of private columns | Free columns |
| --- | --- | ---: |
| First ten rows outside the reserve | five at 5 and five at 25 | 4 |
| Other twelve rows | six at 2 and six at 7 | 5 |

Expand each positive price $p$ into a path of $2p-1$ edges, red at the odd positions. The path uses $p$ red edges when selected and zero when omitted, by the two possible alternating configurations. The result has 426 vertices and 765 edges.

The sum of all prices is 204. Let $(a,b,c,d)$ count omitted private positions of the four prices, in table order. A matching of cost 132 would give

$$
5a+25b+2c+7d=72,\qquad a+b\le4,\qquad c+d\le5.
$$

Modulo five, $c+d\equiv1$, so $c+d=1$. The first part of the sum must then be 70 or 65. At most two 25s are possible, and filling the other two slots with fives gives only 60. This rules out the target. The two bounds can be verified using only the odd records for the sets of row numbers 9 through 18 and 19 through 30, inclusive. The tests check that either of these records alone leaves a candidate.

**Why averages are misleading here.** Two exact-sum omission vectors are $(3,2,0,1)$ and $(0,1,6,5)$. The first exceeds the first capacity and the second exceeds the second. Their mixture with weights $3/4,1/4$ uses 4 and $7/2$ slots in expectation. In fact the row calculation of [the earlier pricing method](agreement.md) admits zero average discrepancy. Within each vector choose the omitted rows uniformly by price, and let each displaced row choose a column uniformly from its pool. Each column now receives at most one request in expectation. Expected shortfalls sum to nine, so the nine reserve rows can independently distribute their choices in proportion to those shortfalls. These are local assignments of exact cost 132. No consistent matching exists.

## 6. A lower bound for restrictions on the original graph

### 6.1 Construction and spectrum

Let $m=4k+2$ for $k\ge1$. Make two disjoint blue cliques on $a_0,\ldots,a_m$ and $b_0,\ldots,b_m$. For $1\le i\le m$ add the blue edge $a_i b_i$ and a vertex $u_i$ with blue edges to $a_0,b_0$. Give $u_i$ two further choices, of cost 2 to $a_i$ and cost 1 to $b_i$. Add one special choice of cost $m+1$ between $a_0$ and $b_0$. Expand positive costs by the same paths as in Section 5. This is a simple connected graph on $7m+2$ vertices.

Take $t=2m+1+m/2$. Any solution must use the special path since the other choices contribute at most $2m$. Then $u_i$ must choose one of its two positive options. Let $I$ be the indices taking the cost-two option. The cost is $2m+1+|I|$. Each bridge $a_i b_i$ has one end taken. The vertices still needing blue edges in the two cliques are

$$A_I=\{a_i:1\le i\le m,\ i\notin I\},\qquad B_I=\{b_i:i\in I\}.$$

Each clique must match internally. They can do so exactly when $|I|$ is even. Thus $t$ is impossible, and $t-1$ and $t+1$ occur.

When the special path is unused, a useful flexibility appears. Fix any $j$ and let $u_j$ use a blue option while all other selectors use arbitrary positive options. Before the blue choice at $u_j$, if $p$ of the other selectors picked the $a$ side, the remaining clique sizes are $m+1-p$ and $p+2$. Precisely one is odd. Have $u_j$ take the index-zero vertex on that side, leaving both even. Both total parities therefore occur in the full graph.

All edges of the graph are usable in ordinary perfect matchings. For instance, to use a bridge at $i$, let $u_i$ and one other $u_j$ take the two index-zero vertices, choose $b$ for every other selector, and use both bridges at $i,j$. Internal edges away from index zero are available by leaving the corresponding clique intact with the special path taken. For an edge from index zero inside a clique, leave the special path unused, select one vertex of that clique other than the requested endpoint and send all remaining selectors to the other clique. Both remaining sizes are even. The flexibility above also permits each of the blue options of a selector. Each positive option occurs both selected and unselected, so the same conclusion holds for its path edges.

### 6.2 What is being bounded?

Write $x(I)$ for the red indicators just described, with the special path selected and $|I|=m/2$. All these vectors already have the target count and select disjoint edges. Allow the following restrictions, each on the **original** graph.

1. Any real linear inequality in the red indicators valid for every perfect matching before specifying its weight.
2. Any affine congruence in those indicators valid for every such matching, or even membership in their full integer affine lattice.
3. The boundary rule of Section 2 for any $U$.

The certificate must rule out all red vectors of the target count by these restrictions. We do not allow new variables, case splits or the use of the target in deriving additional inequalities. This last distinction is essential.

**Claim.** Every such certificate needs at least $\binom{m}{m/2}$ inequalities, counting boundary rules as inequalities.

**Linear inequalities.** For distinct $I,J$ pick an index in $I\setminus J$. Toggle that selector in both patterns. Both new sets have even size and hence extend. Their red vectors sum to $x(I)+x(J)$, including the individual bits on the paths. A valid linear inequality cannot fail at both $x(I)$ and $x(J)$ since it holds at their midpoint.

**Congruences.** Start at the feasible vector with the special path used and $I=\varnothing$. The change that toggles any selector $i$ is the difference of two feasible red vectors. To see this leave the special path unused and use the flexibility in Section 6.1 with an omitted selector $j\ne i$. Change only selector $i$ among the positive choices. The blue option at $j$ can change without affecting the red vector. Summing these differences shows every $x(I)$ belongs to the integer affine lattice.

**Boundary rules.** We show that any one such rule excludes at most one $x(I)$. Uncovered vertices consist of $A_I,B_I$ and isolated blue pairs in the path interiors. An interior pair adds at most zero to the excess of odd pieces over available outside neighbors. Taking one endpoint gives one odd piece and one available neighbor, and taking neither or both gives no excess. Covered path vertices contribute no odd piece. Ignore these disjoint pairs in what follows.

All selectors and the two index-zero vertices are covered. Put $A=\{a_1,\ldots,a_m\}$ and $B=\{b_1,\ldots,b_m\}$. Within $U$, the uncovered vertices from each of the two cliques belong to at most one component, since the vertices in that clique are mutually adjacent.

* If $U$ meets both $A$ and $B$, all uncovered clique vertices outside $U$ are outside neighbors. With two or more of them the boundary rule cannot fail. With exactly one, the number of uncovered clique vertices inside is odd, so just one of the at most two pieces has odd residual order. Failure therefore requires all of $A_I\cup B_I$ to be inside $U$, with the two sets in different components. No pair $a_i,b_i$ can then both belong to $U$ because of their blue bridge. Consequently $U$ contains exactly one member of each pair, specifying $I$ uniquely.
* If $U$ meets $A$ alone, failure requires every member of $A_I$ to lie inside and no member of $B_I$ to be adjacent to $U$. The bridges force $U\cap A=A_I$. The other side is symmetric. When neither side is met there is no uncovered clique vertex inside.

This proves the claim for the indicated family of restrictions. In particular, keeping the original graph throughout can force exponential proof size even if no effort is charged for discovering the best vertex sets.

## 7. Using the target changes the proof

Here is a short certificate for the same instance. We refer to each positive path by its common bit.

1. Require at most one positive option at each $u_i$. The cost already forces the special path to be used. The first sweep removes every blue edge incident to $a_0$ or $b_0$, as well as the blue edges inside that path.
2. Each selector now has no blue option. Its singleton odd rule requires one positive choice. The second sweep removes the bridges $a_i b_i$, because every remaining red choice covers at least one endpoint of each.
3. Use the boundary rule on $A\cup B$. There are no outside neighbors in the updated blue graph. Both cliques must have even residual order. Their two residual sizes are $m-|I|$ and $|I|$, and the target forces both to be odd.

The restriction in step 3 would be false for some matchings on the original graph. Its derivation is valid because each deletion has a separate justification using the target and the earlier records.

For $m\ge6$ the implementation's two sweeps remove exactly the indicated core edges. After step 1 any two ordinary indices may both be assigned to the same side in a pattern of size $m/2$, and either positive option is possible at any given selector. Thus every within-clique blue edge away from index zero and every cost-two path's internal blue edge can still survive individually. In step 3 the original vertex names are immaterial. The two odd uncovered clique parts expand back to $A,B$ by the enlargement in Section 3.

In the short proof the star and singleton restrictions of each selector concern its two bits alone. Read them consecutively. There is a single additional parity mask with two bits, and the total cost is $O(m)$. This gives polynomial verification time for the family. When calculating the variable order in the last table the generator orders each selector's two red choices together, even after merging the red edges along their paths.


### 7.1 Why this table cannot settle the general time bound

Even with the deletions, the particular implementation can have exponentially many simultaneous states. Here is a direct example requiring no search for a negative answer.

Take a complete bipartite graph with $4s$ vertices per side, numbered with rows first. Color the last $2s$ rows against the last $2s$ columns blue and every other position red. Request $3s$ red edges. List edges in row order. This is an interior target. The possible extremes are $2s$ and $4s$.

The initial star rules cover the rows, since the first $2s$ rows have maximum red degree, win ties against columns, and meet every column. The first $2s$ columns have no incident blue edges, so each must have at least one red incidence. Their singleton rules together with the row rules connect all red items, and the initial table processes them in input order.

After the first $s$ rows, any $s$ of the first $2s$ columns can have been used once. Every such prefix extends to a solution. Send the next $s$ rows to the last column half, $s$ rows of the last half to the unused columns of the first half, and complete in blue. For each of the first $2s$ columns, the remaining budget of its singleton rule records whether it has been used. Indeed when $q$ incident items remain, its omission budget is $q$ if already used once and $q-1$ otherwise. The states for the different subsets are distinct. The first table has width at least $\binom{2s}{s}$, before any sweep.

Thus removing the state cap in this algorithm does **not** give a polynomial-time solution.

**Changing the order alone cannot fix this family.** Keep the singleton lower bounds and the same table. Reserve $s$ rows and $s$ columns from the first halves. Outside that square fix the completion just described. All $s!$ permutations in the reserved square now extend at the target. Consider any item order and the prefix containing $\lfloor s^2/2\rfloor$ entries of this square.

For a uniform permutation let $Y$ count its chosen square entries in the prefix. The expectation is $\lfloor s^2/2\rfloor/s$. The variance is at most $5s/4$. Indeed each row indicator contributes at most $1/4$, and for two different rows the joint probability is at most $s/(s-1)$ times the product of the two probabilities, by drawing two distinct columns. Summing the covariance bound $1/(s-1)$ over ordered row pairs proves the estimate. For sufficiently large $s$, Chebyshev's inequality places at least half of the permutations in $s/4\le Y\le3s/4$.

The state distinguishes which square rows and columns are used in the prefix. If the status of a vertex differs across two permutations, it necessarily has items on both sides of the prefix boundary, so its singleton rule is still open and its remaining budgets differ by one. For fixed sets of $j$ rows and $j$ columns there are at most $j!(s-j)!$ permutations using exactly these sets in the prefix. Thus the width in **every** order is at least $\frac12\binom{s}{\lfloor s/4\rfloor}$ for large $s$. The argument concerns this table, including its records for individual vertices. More compressed representations or a different algorithm could handle this graph easily.

## 8. Reproduction

~~~sh
python3 -B -m unittest -v test_learned
python3 -B verify_learned.py --family cuts_tables
python3 -B verify_learned.py --family cuts_core
python3 -B verify_learned.py
~~~

The table test compares all possible bit choices with the computed eligibility of each blue edge on small instances, including random lists of previously obtained restrictions. The core test enumerates all subsets of the two cliques for $m=6$, checking both the linear odd and the boundary rule against all 20 possible index sets. Section 6 also covers sets containing auxiliary vertices.

The full comparisons in this run gave the following results.

| Group | Graph inputs | Queries | Yes | No | Unknown |
| --- | ---: | ---: | ---: | ---: | ---: |
| All four-vertex inputs with each possible pair absent, red, blue or both | 4,096 | 12,288 | 8,103 | 4,185 | 0 |
| All binary colorings of the complete graph on six vertices | 32,768 | 131,072 | 114,626 | 16,446 | 0 |
| Seeded general graphs with up to 12 vertices | 500 | 2,569 | 1,745 | 814 | 10 |
| Seeded nonnegative weights with up to 12 vertices | 180 | 3,920 | 1,612 | 2,272 | 36 |

The first two groups use the complete solver. For the last two groups the verifier deliberately limits the solver to 1,800 states per layer and 32 trials. Those 46 inconclusive answers were checked again with limits of 60,000 states and 500 trials. The rerun gave 43 matchings and three exclusions, reaching at most 7,385 states and 11 trials. The larger limits affect this experiment only. The exhaustive reference was [the small-graph recurrence](verify_decision.py). Every conclusive answer was also checked by replaying the certificate or checking the input edge indices.

The table test checked 29,286 individual rule evaluations and the unions of surviving blue edges for 1,146 nonempty tables. The core test checked 32,766 inequalities. All of these checks were performed within this project. They do not substitute for independent proof review.
