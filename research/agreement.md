# Exact weight first, then agreement between endpoints

> **Research draft · Awaiting independent review**
>
> We study [Chao Xu's question about Deterministic Exact Matching](https://chaoxu.prof/pages/open-problems.html). The general polynomial-time bound is open. No priority claim is made.

[Decision procedure](decision.md) · [Pricing algorithm](agreement.py) · [Counterexample generator](local_prices.py) · [Tests](test_decision.py) · [Reproduction](verify_decision.py)

## 1. A missed count with one shared resource

A graph with **604 vertices and 951 edges** has a gap at 230 red edges. There are 106,686,720,000 perfect matchings at 229 and 20,003,760,000 at 231. The [earlier polynomial probe](https://github.com/fermionoid/deterministic-exact-matching/blob/c7d1e2e7f23a1e1a047b08f6b3491aee748b83ce/research/decision.py) returned `unknown`. All 17 moduli from 2 through 18 had a witness with the target residue. The new test excludes 230 with two optimizations, and constructs actual matchings at both neighbors.

To see the obstruction, begin with a 31-by-31 assignment. Seven rows and seven columns are reserved. Every position in a reserved row or a reserved column is available at cost zero. On the remaining 24 rows and 24 columns only the diagonal is allowed. The prices on that diagonal are ten fives, seven seventeens and seven eighteens. Replace each positive price $w$ by a private alternating path of length $2w-1$ starting and ending with red. This is the binary encoding of [Section 2](decision.md#2-how-the-examples-work).

The diagonal would cost 295. To save 65, let $a,b,c$ count omitted diagonal entries of each price. Then

$$5a+17b+18c=65,\qquad a\le10,\quad b,c\le7.$$

Checking $c=0,1,2,3$ gives only $(6,1,1)$. That would require **eight** nonreserved rows to use the **seven** reserved columns. No such assignment exists.

For totals 229 and 231 the omissions can be $(3,3,0)$ and $(2,0,3)$ respectively. These are the only triples within capacity. For a fixed set of $k\le7$ omitted entries there are $(7!)^2/(7-k)!$ completions. First inject the $k$ displaced rows into the seven reserved columns, then assign the seven reserved rows to the seven remaining columns. Multiplication by the numbers of omitted sets gives the counts above.

~~~sh
python3 decision_cases.py budget > budget.json
python3 decision.py --probe budget.json
python3 -B -m unittest -v test_decision.DecisionTests.test_shared_columns
~~~

## 2. A price that rules out all profiles

Take a list of menus. Each option has a primary integer cost and a vector contribution. Choose one option per menu with **exactly** the specified total cost. Subtract a prescribed demand vector from the sum of contributions to get the discrepancy $D$. We want $D=0$.

* On a bipartite graph take one menu per row, with its incident edges as options. Charge the edge price to the row. The vector contribution is one unit at the chosen column and each column demands one. Columns offering the same row and cost pairs may be grouped, with demand equal to group size. A balanced choice can be expanded by distributing the rows arbitrarily over their indicated groups. Every required price is available at every column in its group.
* On an arbitrary graph order the endpoints of each edge and split its price between them. Take one menu per vertex. Choosing an edge contributes $+1$ at its edge coordinate at the first endpoint and $-1$ at the second. Demand zero everywhere. At discrepancy zero, each chosen edge has been chosen by both endpoints and the edges form a perfect matching.

For any integer vector $p$ compute the minimum $p\cdot D$ among the exact-cost choices. Starting with minus the price of demand, process one menu at a time. Store the lowest price and a predecessor for each attainable primary sum. This is polynomial when the range of primary sums is polynomial, as it is for the binary input and its reductions in the solver. Negative primary costs pose no problem.

An empty table at the target or a strictly positive minimum is a negative certificate. The latter comes with the prices and can be checked by one table computation. A balanced minimizing choice is a positive certificate. The prefix table never has a separate dimension per discrepancy coordinate.

### Trying a Hall obstruction

For a bipartite input, choose any profile of row costs with the required sum. Test for a matching that pays precisely those costs. From a maximum matching that fails to cover every row, start at the uncovered rows, follow allowed edges to columns and then matched edges back to rows. Every reached column is matched, or an augmenting path would exist. The reached rows have fewer neighbors than rows.

Put price one on those neighboring columns and zero elsewhere. This excludes the current profile. To justify a global rejection **minimize the resulting discrepancy price over all profiles of the required total**. If the minimum is nonpositive, try an ordinary matching at the new profile.

**Exactness for one common set of columns.** The construction of Section 1 may use any number $H$ of reserved rows and columns, with any positive integer prices at the other diagonal entries. After a profile has been fixed let $k$ be the number of omitted entries. If $k\le H$ it extends. Otherwise every maximum matching in that profile matches the retained diagonals, sends $H$ of the displaced rows to the reserved columns and places the $H$ reserved rows in nonreserved columns. Indeed at most $H$ displaced rows and at most $H$ reserved rows can be matched, and these bounds can hold together with all retained diagonals. The Hall search reaches exactly the reserved columns.

For any profile, its displaced rows must pay at least $k$ for this set of columns. In the failure case there are more than $H$ nonreserved columns, so the reserved rows, choosing independently, can pay zero. Thus the second table minimizes $k-H$ exactly. A positive minimum rejects. Otherwise the new profile extends. The bound holds for all targets and uses polynomial time in the size of the expanded graph. The algorithm does not require the reserved set as input.

### Looking for other prices

Start at $p_0=0$. If the current minimum is nonpositive and the minimizing discrepancy $D_i$ is nonzero, try $p_{i+1}=p_i+D_i$. The code can stop earlier on an actual matching. If prices repeat, all the intervening discrepancies sum to zero. This gives a uniform mixture meeting demand on average. It rules out a strict price certificate in this particular table. It does not prove feasibility.

Suppose $\|D\|^2\le B$ for every exact-cost choice and there is an integer vector $c$ with $\|c\|^2\le K$ and $c\cdot D\ge1$ for all of them. The update finds a cut within $BK+1$ calls. Indeed $p_i\cdot D_i\le0$ gives $\|p_j\|^2\le jB$, while $c\cdot p_j\ge j$. Cauchy–Schwarz gives $j^2\le KjB$. This is the usual perceptron bound applied to an implicitly specified finite set. In the incidence version $B$ can be taken to be the vertex count. Each nonzero coordinate records a one-sided choice.

The integrated probe tries the profile method where applicable and allows six update rounds per table. It tries both directions of charging and also uses the adjusted costs from [Section 4](decision.md#4-arithmetic-and-endpoint-checks). The standalone function accepts larger budgets. Even unlimited linear pricing cannot resolve the next examples.

## 3. An exponential obstruction for local addition

Consider any finite simple red/blue graph. Let each vertex choose one incident edge independently. We can strengthen this by partitioning the vertices into blocks of size at most $b$. Within one block, require the choices of its vertices to be consistent with a partial matching. In other words, their distinct chosen edges must be pairwise disjoint. Different blocks need not agree.

Give each incidence $(v,e)$ an arbitrary label $a_{v,e}$ in an abelian group. Require that, for every edge $e=uv$,

$$a_{u,e}+a_{v,e}=p_u+p_v+w_e g,$$

where $w_e$ is its red bit, $g$ is a group element and the $p_v$ are vertex offsets. All these choices may depend on the entire input and target. A perfect matching at count $t$ then yields total label $\sum_v p_v+t g$. Several simultaneous price or residue sums are one test over a direct product of groups.

Call a local choice passing if its label is exactly the required total. Its discrepancy vector records the difference between choices at the two ends of every edge. Strengthen the test further by allowing **any real linear prices** to look for a strictly positive minimum discrepancy price over all passing choices.

**Theorem.** For $m\ge3$ and $b\ge1$ there is a connected simple bipartite graph on $2(2b+7)m$ vertices whose red counts are exactly $0,\ldots,2m-2$ except $t=m-1$. For every permitted partition and labeling we have the following alternatives.

* There are at least $\binom{m-1}{\lfloor(m-1)/2\rfloor}$ distinct total labels of locally consistent choices.
* Two passing choices have opposite nonzero discrepancies. Their average meets all demands. In particular no strict linear price certificate exists.

Without the final linear pricing test, making the passing set empty requires at least $2^{m-1}$ distinct total labels. For fixed $b$ these are exponential lower bounds on the number of distinct sums required to exclude this target. They concern a specific form of test. They do not bound the time of arbitrary algorithms, imply that every program must explicitly tabulate the sums, or prevent other uses of the graph.

### 3.1 The graph

Put $r=b+2$. In each of $m$ modules take the following rows and columns, with private names in each module.

| Rows | Count | Allowed columns |
| --- | ---: | --- |
| $U$ | $r$ | $X$ of size $r-1$, plus $P,Q$ |
| $W$ | $r-1$ | $Y$ of size $r$ |
| Helpers | 2 | All local columns and two global columns $L,R$ |

Every indicated block is complete and blue. There are $2r+1$ rows and as many columns per module. The columns $L,R$ are shared by all modules.

Add two routes. Each has $m$ rows and $m-1$ internal columns. In row $j$, numbered $0,\ldots,m-1$, give each of the following options when its index exists.

* Take internal column $j$ in red.
* Take internal column $j-1$ in blue.
* Exit in blue to $P_j$ on the first route or $Q_{m-1-j}$ on the second. Subscripts specify modules.

Each route must exit once. Before the exit, its rows are forced to take their red options, and after it they are forced to take their blue internal options. For exits $P_i,Q_j$ the cost is $m-1+i-j$. If $i=j$, the $r$ rows of $U$ there have just $r-1$ columns left. If $i\ne j$, each module uses all but one of the $Y$ columns for $W$. In each of the two visited modules put $U$ on the remaining $r$ eligible columns, one helper on the unused $Y$ column and the other on a global column. Use different global columns. Each unvisited module can be filled internally. This gives precisely the claimed spectrum.

### 3.2 Three local choices and a fourth that uses both exits

Subtract $p_v$ at each vertex. The labels of any blue pair now sum to zero. Fix the given partition, which can mix vertices of different modules.

In a module pick $x\in X$, $w\in W$, then $u\in U$ outside the block of $x$ and $z\in Y$ outside the block of $w$. Also pick

* $u'\in U$ outside the block of $u$, and $y'\in Y$ outside the block of $z$,
* $x'\in X$ outside the block of $x$, and $w'\in W$ outside the block of $w$.

All four sets have more than $b$ vertices. Use the following choices.

1. **Neutral.** A genuine internal matching.
2. **Positive.** Use pairs $u'x$ and $wy'$. Let $u$ choose $ux$ and $z$ choose $wz$ without reciprocal choices. Match the other rows of $U$ to the rest of $X$, the other rows of $W$ to the rest of $Y$ except $z$, and the helpers to $P,Q$.
3. **Negative.** Use pairs $ux'$ and $w'z$. Let $x$ choose $ux$ and $w$ choose $wz$ without reciprocal choices. Match the remaining rows of $U$ to the unused columns of $X\cup\{P,Q\}$ except $x$. Match the remaining rows of $W$ into the unused columns of $Y$. The helpers take the last two $Y$ columns.
4. **Active.** Use the positive choice, except that the two helpers go to $L,R$ and both routes exit at this module.

The only conflicting edges of a positive choice arise at $x$ and $w$. The vertex $u$ is outside the blocks of both $x$ and $u'$, and $z$ is outside the blocks of both $w$ and $y'$. Thus all choices pass the within-block test. For the negative choice use the conditions on $x',w'$ in the same way. An active choice uses genuine reciprocal edges for the two exits and the two helper assignments. This proves consistency even for blocks meeting several modules.

Let

$$\Delta_i=a_{u,ux}+a_{z,wz}$$

in module $i$, using the shifted labels. The positive choice adds $\Delta_i$ and the negative choice adds $-\Delta_i$. Their discrepancy vectors are opposites. An active choice has the same discrepancies as a positive choice. Its two completed routes and all matched pairs together add exactly $(m-1)g$.

### 3.3 The collision

Keep the last module active and vary the positive and neutral choices over the first $m-1$ modules. The resulting label sums are a common translate of the subset sums of their $\Delta_i$. If two different subsets have the same sum, cancel their intersection to get a nonempty signed relation with coefficients in $\{-1,0,1\}$. Reverse its sign if necessary to have a positive entry.

Now use the first $m-1$ modules for that relation, with one positive module made active, and leave the last module neutral. Give the other modules the indicated positive, negative or neutral choices. The routes now use the new active position. The relation sums to zero, so the resulting local choice passes at $m-1$. This proves the $2^{m-1}$ requirement for an empty passing set.

If the original subsets have the same size, both signs occur. Reverse all signs and activate one of the new positive positions. The two passing choices have opposite discrepancies at every individual edge, since changing the route changes only reciprocal choices. The discrepancies are nonzero and average to zero. Applying the pigeonhole principle to the subsets of size $\lfloor(m-1)/2\rfloor$ proves the theorem. $\square$

**Limit of the argument.** On these graphs asking whether $P_i$ and $Q_i$ can be used as exits together immediately reveals the Hall failure. The obstruction survives small local checks and aggregation by sums, but the relationship between the two exits is decisive.

## 4. Checking the calculations

~~~sh
python3 -B -m unittest -v test_decision
python3 -B verify_decision.py --family agreement
python3 -B verify_decision.py --family shared
python3 -B verify_decision.py --family pricing
python3 -B verify_decision.py --family local_sums
~~~

On 160 shared-column instances the two tables settled all 10,812 targets tested. We recovered 4,639 matchings, found 2,108 empty cost tables and excluded another 4,065 targets by a price certificate. On 240 other weighted graph instances the isolated pricing stage accepted 175 targets, rejected 2,819 and was inconclusive on 3,192. All conclusive answers agreed with enumeration.

The menu tests compared 23,112 linear objectives with explicit choices and checked the iteration bound in 535 instances with small separating vectors. The last check constructs actual local choices and checks every vertex block, both total labels and every coordinate of the discrepancy. We verified 144 pairs of opposite discrepancies, 2,688 ordered pairs of different exits, and all attainable totals by direct matching enumeration on three small instances. This is a finite test of the construction. It does not quantify over all labels. The proofs above await independent review.
