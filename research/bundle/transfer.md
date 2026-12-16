# How far must a test move from the all-ones table?

**Research draft for independent review.** This is a positive control and a query bound for the [equal-support examples](serial.md). One fixed assignment using only 1 and 2 exposes the right answer on every nonconstant colouring of the small example below. We also relate blind tests on the [larger encoding](template.md) to tests on the original input. The statements concern scalar Pfaffian coefficients, not lower bounds on algorithms that inspect the graph. Developed with Codex for @fermionoid.

[Transfer rules](transfer.py) · [Tests](test_transfer.py) · [Explicit 45 positions](table-45.json)

## 1. One fixed pattern for all fourteen colourings

Start with a two-by-two board, any nonconstant red-blue colouring, and old target one. Apply the two-colour [serial construction](serial.md#3-serial-composition) with $q=9$. The new target is 933. Use exactly the same 45 physical edge positions for every colouring, **doubling** those entries and leaving all others at one.

In copy A there are five real chains, one per old position and one for the anchor. In each of the nine switches of each chain double one of the two active-only blue edges incident to its left terminal. Use the same side throughout except for the first switch of the first old position, where the other side is used. The [implementation](transfer.py) also accounts for changes in the ordering convention.

This induces the small table with entries $(-1,1,1,1)$ in row-major order. The two permutations now contribute the same sign to the old determinant, so neither a singleton nor the sum of both can vanish. This works simultaneously for all fourteen inputs. In the case of a solution known in advance, 27 changed entries suffice. Without advance knowledge of the colouring, a single table covering all fourteen needs at least 45 edits. We prove this minimum in §4.

## 2. From one old test to one new test

The following works for any instance in the [two-colour family](serial.md) and for the [fixed template](template.md). Let $M$ be the number of possible real slots in a copy, including any padding and the anchor. Let $H$ be the number of pairs in the fully real copy. We use the same centres and order conventions as in those notes. The two-colour code takes $M$ from the fixed ordered edge list. The template takes positions of a complete graph or board, including missing slots.

A switch has two inactive completions of the same sign and two active completions of opposite signs. The two blue edges incident to its left terminal distinguish the active completions and are absent in both inactive ones. Incrementing either multiplier by one gives an active amplitude of $+1$ or $-1$ up to the chosen orientation. The inactive amplitude remains two. More generally incrementing the first by $a$ gives a signed amplitude proportional to $a$.

To simulate any old integer table $u$, leave B untouched. In A put a unit increment on one active-only edge in each switch other than the first of its chain. In the first switch use an increment equal to the desired old multiplier, up to the orientation sign. A padding edge and the anchor receive multiplier one in the old table. For a zero slot multiplier the whole chain can simply be left untouched. The orientation sign of a chain is computed by comparing one active completion with the inactive reference plus a direct edge on its endpoints. The two matchings cover the same ordered vertices, so their sign ratio is independent of everything outside. Choose the common sign of the anchor as reference.

The untouched B switches prohibit any surviving term with a real B edge. Therefore the target only receives contributions from active A and the entirely dummy B state. Splices cancel. All surviving outer terms have exactly $qH$ active switches, and every unselected switch contributes the same constant. In particular the new coefficient is precisely the old coefficient times a nonzero constant of absolute value

$$
d\cdot 2^{M(2q+1)-qH},
$$

where the dummy magnitude $d$ is one in the general construction and $H+1$ in the bipartite construction.

**Two numerical values.** For signed powers $\pm 2^j$ with $0\le j\le q$, choose the side to double at the first switch to encode the sign, and double the forced meter in $j$ switches of that chain. Meters are used only in the active state. This realizes every such old test, including zeros by the untouched-chain rule, with new multipliers in $\{1,2\}$. Meters are not needed for old signs alone.

## 3. From one new test to at most two old tests

Allow arbitrary rational multipliers. Each chain can be summed in its two states. Let $I_e$ be the signed amplitude when the chain is inactive, measured relative to an inactive reference. Let $A_e$ be the amplitude when it is active, measured relative to the same reference and a direct edge. These are computed **without** red markers. Inactive amplitudes are products of joining-edge values and sums of two local monomials. Active amplitudes are products of differences, with a fixed sign. This calculation is polynomial time with polynomial bit length.

Condition on which copy is fully real. Its ordinary matching $P$ of old positions is the only part left variable on those vertices. The active copy's guard states are fixed. Its dummy edges are unused, and the availability of a splice is independent of which target matching was chosen. The passive copy, selector, anchor and padding contribute a scalar independent of $P$. Consequently the dependence on $P$ in this branch is exactly

$$
\epsilon(P)\prod_{e\in P} A_e\prod_{e\notin P} I_e
$$

up to a common factor. The second product uses the fixed universe of old slots, including positions that are physically present but encoded as missing in the uniform template. An absent input position cannot occur in $P$.

If every $I_e$ is nonzero, divide out their product and use the old table $A_e/I_e$. Otherwise every position with $I_e=0$ is forced. If two forced positions conflict the branch is zero. For compatible forced positions use $A_e$ on each, zero on competing positions meeting their endpoints, and $A_e/I_e$ elsewhere. If a forced position is absent or has $A_e=0$, this rule also gives zero. The common scalar removed in this case is the product of the **nonzero** inactive amplitudes. Clearing denominators rescales an old homogeneous polynomial without affecting nonvanishing.

If the new coefficient is nonzero at least one branch is nonzero, so at least one of these two old tests succeeds. The scalar contributed by the idle part need never be computed. For tables chosen before seeing the input colours on the fixed template, the two old assignments are also determined before seeing those colours. Only the meter colours vary, while the amplitudes above use the raw numerical multipliers. In particular the pullback is a reduction for nonvanishing, not a reconstruction of the exact scalar from two oracle replies.

This gives a two-way comparison of the **list length** for the fixed labelled template and the old problem. Each old test can be pushed forward once. Each new test gives at most two old tests. This result allows unrestricted polynomial-bit integers after clearing denominators. It does not preserve an arbitrary alphabet or edit budget. The observation that two values suffice in §1 uses **known positions**, whereas the [alphabet lower bound](serial.md#5-a-sharp-blind-alphabet-bound-on-connected-instances) allows unknown permutations of the shores.

## 4. The exact covering problem for target one

Take a complete $n$ by $n$ board, $n\ge2$, with target one. The colouring is unknown and nonconstant. The ordered geometry of its two-colour serial encoding is known. Fix an integer $n\le s\le n^2$. Each table may change at most $q(s+1)$ multipliers from one. Let $T(n,s)$ denote the smallest number of fixed rational tables that detect every feasible colouring by at least one nonzero target coefficient.

**Theorem.** $T(n,s)$ equals the minimum number of subsets of at most $s$ positions in an $n$ by $n$ board whose contained permutations together cover every permutation.

**Lower bound.** A chain is enabled only if every one of its active squares has at least one edit on the square. Otherwise the target terms using this chain cancel under a local flip. A contributing branch needs an enabled anchor. Across the two copies there can therefore be at most $s$ enabled nonanchor positions in total, since the squares have disjoint physical edges and each chain uses at least $q$ of them. A table enabling neither anchor covers nothing. Combine the enabled old positions from both copies into one subset.

For a given permutation, colour just $n-1$ of its positions blue and all others red. The prescribed count forces all these blue edges and hence the remaining position of that permutation. It is the unique old solution. A successful table for this colouring must enable all its edges in a single active copy. Thus the union subsets cover the permutations. At $n=2$ a single subset must have all four positions, proving the lower bound of $5q$ in §1.

**Upper bound.** For each subset in a cover, assign zero on all other old positions. Consider every feasible colouring having a solution within this subset. Each gives a nonzero polynomial in the retained positions, because distinct matchings give distinct monomials. One integer assignment simultaneously avoids their zeros by the union bound and the polynomial grid bound. For example a grid of size $1+n2^{n^2}$ on each coordinate suffices. The bit length is polynomial. Pushing the test forward changes at most $q(s+1)$ positions, since entirely untouched chains encode zeros. This proves equality. The existence argument for choosing these values is nonuniform.

## 5. Almost the full board is required for polynomially many tests

Let $\alpha=s/n^2$. Uniformly for $\alpha$ bounded away from zero,

$$
\log T(n,s) = n\log(1/\alpha)+O(\log n).
$$

In particular the number of tables can be polynomial only if the number of omitted positions per covering subset is $O(n\log n)$. Conversely a deficit of this order admits a polynomial-size cover. This is a statement of size, with no efficient search for the covering family asserted.

For the elementary upper bound choose $d=\lfloor s/n\rfloor$ uniformly random positions independently **in each row**, without replacement in that row. A fixed permutation survives with probability $(d/n)^n$. Sampling $\lceil(1+\log(n!))(n/d)^n\rceil$ boards suffices by the union bound. Rounding $s/n$ costs only a constant in the logarithm when $\alpha$ is bounded below.

For the lower bound, let row sizes be $a_i\ge1$. A zero row covers nothing. The number of contained permutations is at most $\prod_i (a_i!)^{1/a_i}$ by Brégman's inequality. For completeness, take a uniformly random contained permutation and reveal it in independent random row order. Conditional entropy at one row is at most the expected logarithm of the number of available choices. For any fixed permutation, the rank of that row among the rows assigned its allowed columns is uniform, giving the average of $\log 1,\ldots,\log a_i$. Sum by the chain rule. This is [Radhakrishnan's entropy proof](https://doi.org/10.1006/jcta.1996.2727).

Put $d_0=s/n$. For $1\le a\le n$ one has

$$
\frac{\log(a!)}a\le
\log d_0-1+\frac{a-d_0}{d_0}+\frac{8(1+\log n)}{d_0}.
$$

For $a\ge d_0/8$, use $\log(a!)\le a\log a-a+1+\log a$ and the tangent bound for $\log a$. For smaller $a$, use $\log(a!)/a\le\log a$ and $\log 8>2$. Sum the inequality using $\sum a_i\le nd_0$, then divide by $n!$ using $\log(n!)\ge n\log n-n$. The fraction of covered permutations is at most $\alpha^n\exp(O((1+\log n)/\alpha))$. This proves the stated estimate. If $\alpha$ is not bounded below, comparison to a board budget of one half rules out infinitely many such small budgets for any polynomial-size list.

The conclusion applies to nonadaptive lists and also to a deterministic algorithm seeing only the target coefficient before its first hit, if it must distinguish a zero response on every call. It does not apply to adaptive access to **all** coefficients. At $q$ edits one can recover colour information from other coefficients as shown in [the serial example](serial.md#4-two-different-edit-thresholds).

## 6. Reproduction

Use the standard library, CPython 3.13.17 and assertions enabled, in this directory. The programs use no training or inference services.

~~~sh
python3 -B test_transfer.py product 201226 72
python3 -B test_transfer.py binary 201217 500
for i in 0 1 2
do
    python3 -B test_transfer.py common "$i" 9
done
for i in 1 2 3 4 5 6 7 8 9 10 11 12 13 14
do
    python3 -B test_transfer.py complete "$i" 9
done
~~~

The last loop independently evaluates sparse determinants of the 6,772-vertex instances on full interpolation grids modulo 1,000,003. There were 42,042 numerical determinants across the fourteen grids. Degree bounds came from counting physical rows or columns incident to red edges. The same 45 zero-based edge IDs were used throughout. The recording in [table-45.json](table-45.json) includes those IDs, the prime, and every residue.

| Old target matchings | Colourings | New determinant coefficient at 933 modulo 1,000,003 |
| ---: | ---: | ---: |
| 0 | 2 | 0 |
| 1 | 8 | 556,101 |
| 2 | 4 | 112,199 |

With the indicated row and column order, these equal the old matching count times $-2^{70}$ modulo the test prime. The three nonconstant examples in [the previous note](serial.md#1-a-concrete-comparison) were also tested with a different assignment using 1, 2 and 4. There the original multipliers were $(3,1,1,3)$, and the three lifted residues were 0, 551,207 and 995,109.

The branch-product checks compared 2,160 products over five base graphs, with 494 branch tests containing at least one forced position, including 237 conflicts. A separate test checked the transfer of 500 signed power-of-two tables including zeros. These checks use the stored grouping. The determinant grids instead operate directly on the physical edge lists.

All results here concern the serial construction with a known layout. No general deterministic polynomial-time algorithm follows from the numerical example or the covering theorem.
