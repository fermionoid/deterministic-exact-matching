# How many distinct edge weights does a universal Pfaffian test need?

**Research draft for independent review.** [Chao Xu's question](https://chaoxu.prof/pages/open-problems.html) asks for a deterministic polynomial-time algorithm for Exact Matching. This note addresses one specific route, testing the requested coefficient of a Pfaffian with a list of assignments fixed before seeing the input. There is a sharp threshold in the *number of different numerical values* per assignment. The upper bound is nonuniform. It does not give a polynomial-time construction of the list. Developed with Codex for @fermionoid.

[Integer implementation](palette.py) · [Independent finite checks](test_palette.py) · [Local arithmetic in Lean](../Palette.lean) · [Related sign and cover bounds](trade-barrier.md)

**Constructive follow-up.** With a linear bound on the number of distinct indecomposable zero-gain exchanges, an [explicit list](explicit.md) attains the same alphabet order. That construction needs no advance knowledge of the cycles. On unrestricted graphs their number can be exponential.

## 1. Model and result

Use a fixed order on $N=2h$ vertices. For a red or blue edge $e$, let $w_e$ be its red bit. An assignment specifies an integer $u_e$ at every possible position, with upper-triangular signs included. A test returns the exact integer

$$
P_{G,r}(u)=[z^r]\mathrm{Pf}(A(z)),\qquad
A_{ij}(z)=\sum_{e=ij}u_e z^{w_e}\quad(i<j).
$$

The lower triangle is obtained by skew symmetry and the diagonal is zero. Equivalently, sum the signed products of $u_e$ over perfect matchings with exactly $r$ red edges. Any nonzero value proves existence. A **universal list** for $N$ must give at least one nonzero value on every feasible labelled input and target. It is fixed before seeing the graph. All tests in this note are scalar evaluations. Assignments depending on the input, symbolic substitutes for edge weights and algorithms that can use the graph in other ways are not subject to this lower bound.

The **alphabet size** is the number of distinct multipliers available per assignment, not the bit length, largest value, number of coordinates or number of independent choices. Zero counts as a value if it is used on an available position. The lower bound even allows different alphabets on different tests and arbitrary choices of the multipliers in a field. The upper bound uses a single explicit set of small positive integers.

**Theorem.** A polynomial-size universal list exists at alphabet size

$$
\Theta\left(\sqrt{N/\log N}\right).
$$

More precisely, every fixed positive constant times this scale suffices for all large $N$, with a polynomial exponent depending on that constant. A smaller order of growth forces superpolynomial list size. The upper bound applies to all simple graphs and every red target. It also works for multigraphs by giving the two colours disjoint alphabets and grouping same-colour parallel copies. The lower bound already holds on bipartite graphs made of disjoint squares, all blue, with target zero. It also holds when a target is specified in advance, by colouring a fixed number of whole rows red in that construction.

One test in the upper bound has success probability at least

$$
(1-4/s^2)^{h}
$$

with $s\ge3$ possible values per position, chosen independently. Here $s$ is the alphabet size in simple graphs and half the total alphabet size in the two-colour parallel version. In particular $s$ of order $\sqrt N$ gives constant success probability. The bound is independent of the crossing rank, the number of exceptional edges and the number of target matchings.

**What this changes.** The argument pays for a cancellation only when two endpoints are exposed together. Treating the edge polynomial as an arbitrary multilinear polynomial gives a loss of order $1/s$ at each step. Here the loss is at most $4/s^2$. The alphabet is explicit. Its use still requires independent random choices, or a deterministic replacement for an existential list.

For context, [El Maalouly's survey](https://arxiv.org/abs/2203.13899) discusses the randomized Exact Matching result and deterministic variants. [Fenner, Gurjar and Thierauf](https://arxiv.org/abs/1601.06319) construct isolating weights for bipartite perfect matching in quasi-NC. Our numerical multipliers do not have to isolate a matching. We make no claim of priority.

## 2. An explicit alphabet

Call a finite set of integers rigid if every affine function of nonzero slope other than the identity takes at most two of its elements back into the set. For $s\ge1$ take

$$
m=2s^2+1,\qquad L_i=i+m i^2,\qquad 1\le i\le s.
$$

The $s$ values are positive, distinct and at most $2s^4+s^2+s$. To see rigidity, suppose a nonconstant affine map takes $L_i,L_j,L_k$ to $L_a,L_b,L_c$, respectively, with the three inputs distinct. The images are distinct. Cross multiplication gives

$$
(L_i-L_j)(L_a-L_c)=(L_i-L_k)(L_a-L_b).
$$

Use $L_i-L_j=(i-j)(1+m(i+j))$. Reducing modulo $m$ shows that $(i-j)(a-c)$ equals $(i-k)(a-b)$ as integers, because the difference has absolute value at most $2s^2<m$. Divide both sides of the factored equality by this common nonzero product. The remaining equality is

$$
(1+m(i+j))(1+m(a+c))=(1+m(i+k))(1+m(a+b)).
$$

Subtract one, divide by $m$ and reduce modulo $m$ again. This gives $j-k=b-c$, since the absolute difference is at most $2s<m$. Comparing the two small products now gives $i-j=a-b$. Finally $(i+j)(a+c)=(i+k)(a+b)$ gives $a+c=i+k$, using $j\ne k$. Together these equations force $i=a,j=b,k=c$. Thus the map is the identity. The proof is over characteristic zero. It does not assume that reduction of the alphabet into any given finite field preserves rigidity.

## 3. The local cancellation bound

Take independent uniform $X,Y,Z$ from a rigid set of size $s$. For arbitrary fixed integer coefficients with $A a\ne0$,

$$
\Pr[AX=aYZ+bY+cZ+d]\le 4/s^2.
$$

Fix $Z=z$. The map from $Y$ to $X$ has slope $(az+b)/A$. There is at most one value of $z$ giving slope zero and at most one giving slope one. Charge each of these exceptional values at most $s$ pairs $(Y,X)$. At every other $z$ rigidity gives at most two pairs. There are at most $4s$ successful triples out of $s^3$. The coefficients may have any signs or sizes.

For two disjoint subsets of size $s$ in the same rigid set, an equation $AX=BY+C$ with $AB\ne0$ has at most two pairs across the subsets. Even the identity has no pairs there. [Palette.lean](../Palette.lean) proves the integer rigidity and counting statements, including both exceptional slopes. The counts are of pairs $(Y,Z)$ admitting an $X$, which is unique since $A\ne0$. The proof also allows $X$ and $Y$ to use different subsets of size $s$ in the same rigid set, and $Z$ to use any $s$ distinct integers.

## 4. Induction on vertex pairs

First take a simple graph. In fact, allow any nonempty family of perfect matchings, each with an arbitrary fixed nonzero integer coefficient, and form its sum of weighted products. Choose a pair $u,v$ used by at least one family member. Expose all multipliers away from both endpoints. Write $X$ for the multiplier on $uv$, and write $Y_i,Z_j$ for the other multipliers at $u,v$. After this exposure the polynomial is

$$
A X+\sum_{i,j} B_{ij}Y_i Z_j. \tag{1}
$$

Before exposure the coefficient $A$ is a nonzero matching polynomial on the remaining vertices. Its terms come from precisely those family members using $uv$. Distinct matchings give distinct remaining monomials. By induction $A$ evaluates nonzero with probability at least $(1-4/s^2)^{h-1}$, starting with a single nonzero constant on zero vertices.

Condition on such an exposure. If all $B_{ij}$ vanish, the result is nonzero since $X$ is positive. Otherwise select one nonzero $B_{ij}$ using only the exposed information. Reveal all remaining variables except $X,Y_i,Z_j$. The chosen mixed coefficient is still nonzero. The event that (1) vanishes now has exactly the form in §3, after changing signs. Crucially, all three unrevealed variables are still independent and uniform. This proves the bound after multiplication by the conditional success probability. The algorithm never needs to know the pair used in this proof.

**Parallel edges.** Discard loops and keep one edge of each colour per pair for decision. A matching of the simplified graph lifts by choosing a representative. Draw independent multipliers for the two colours from two disjoint halves of size $s$ in the construction with $2s$ elements. In (1) the other colour on $uv$ may contribute $A' X'$. If any mixed coefficient is nonzero, reveal $X'$ along with the other variables outside the chosen triple. If none is nonzero and $A'\ne0$, use the two-set bound of §3. The remaining case is immediate. This gives the same estimate. Keeping repeated identical copies with a shared multiplier also works for a fixed input, because their multiplicities are positive and can be absorbed into the matching coefficients. The universal list argument below uses the simplified input.

## 5. Existence versus construction

There are at most $(h+1)4^{\binom N2}$ simplified labelled inputs with a target in range. Each vertex pair may have neither colour, just one of the colours, or both. For a fixed feasible input let $p=(1-4/s^2)^h$. A list of $T$ independent tables misses this input with probability at most $\exp(-pT)$. Therefore

$$
T=\left\lceil\frac{1+\log(h+1)+\binom N2\log 4}{p}\right\rceil
$$

suffices by a union bound. Logs are natural. If $s$ is at least a fixed positive multiple of $\sqrt{N/\log N}$, then $1/p$ is polynomial in $N$. The list has polynomial description length. A polynomial-size list with polynomial-bit entries that works on all these inputs would give polynomial-time decision for that order, and a nonzero test allows witness recovery.

**Missing step.** No procedure here constructs a good list in deterministic polynomial time. Nor can sampling the stated number of tables and seeing all zeroes certify an individual negative answer. A list supplied as advice is not a uniform algorithm. The proof uses fully independent choices across edges and does not give a short random seed.

## 6. The lower bound from disjoint squares

Write $N=4t$ and let $d=2t$ be the number of vertices on each shore. Use all-blue bipartite inputs with target zero. With rows followed by columns, the Pfaffian is a fixed sign times the determinant of the weighted bipartite matrix. Fix any test table with at most $s$ distinct entries in a field.

Build the input by taking two independent random permutations of the rows and columns and pairing consecutive positions on both sides. Between the two rows and two columns at each position pair, include all four edges. Include no other edges. The result is $t$ vertex-disjoint squares. The determinant is, up to sign, the product of the $t$ determinants of size two. Every input is feasible. Colouring all edges out of any fixed $r$ rows red instead gives the same argument at target $r$, since every matching uses exactly one edge at each row. The effective multiplier at each position is still fixed before sampling the squares.

### A two-row collision

Consider any remaining array of order $D$. First sample two rows and two columns **with replacement**. Denote the probability that a random two-by-two submatrix is singular by $p_D$. For $s\ge2$ we claim

$$
p_D \ge \delta_s = \frac{2s-1}{s^3}.
$$

For fixed sampled rows, let $p_{ij}$ be the fraction of columns with ordered pair of symbols $(i,j)$ and let $v=\sum_i p_{ii}$. Equal rows in the sampled submatrix occur with probability $v^2$. Equal columns with unequal entries add a disjoint probability $\sum_{i\ne j}p_{ij}^2$. Both events imply singularity, even for fields of characteristic two. Their sum is at least

$$
f(v)=v^2+\frac{(1-v)^2}{s(s-1)} .
$$

Averaged over the two rows, $\mathbb E v\ge1/s$ by counting equal draws in each column. The function $f$ is convex and nondecreasing from $1/s$ onwards. Hence $\mathbb E f(v)\ge f(1/s)=(2s-1)/s^3$.

A nonsingular sample has distinct rows and distinct columns. Conditioning on those two distinctions, its probability of success is at most

$$
(1-\delta_s)\left(\frac D{D-1}\right)^2 .
$$

This holds for **every** remaining array after fixing the previous square choices, including histories where their tests all succeeded. For the last few choices the displayed bound may exceed one, which is harmless.

### Multiplying the conditional bounds

The probability that one fixed table detects the random graph is at most

$$
(1-\delta_s)^t
\prod_{j=1}^t\left(\frac{2j}{2j-1}\right)^2
=(1-\delta_s)^t\left(\frac{4^t}{\binom{2t}{t}}\right)^2 .
$$

Every universal list must therefore have at least

$$
\left(\frac{\binom{2t}{t}}{4^t}\right)^2 (1-\delta_s)^{-t} \tag{2}
$$

tables, by the union bound. The first factor is at least $(2t+1)^{-2}$. Since $\delta_s\ge1/s^2$, list sizes are superpolynomial for $s=o(\sqrt{N/\log N})$. A one-symbol table never detects a square. For $N=4t+2$, append a disjoint forced edge. All the conclusions concern even orders.

The same argument applies to a deterministic adaptive procedure that sees **only** test values and must distinguish a zero polynomial from all these feasible inputs. Follow its all-zero transcript. It does not apply to an algorithm that inspects the input graph and chooses its tests accordingly.

### The exact exponential rate on squares

For this particular family, (2) is tight up to polynomial factors. Fix an alphabet of $s$ distinct primes and draw each entry independently and uniformly. A two-by-two determinant vanishes exactly when the two products have identical multisets of prime factors. There are $2s^2-s$ singular choices out of $s^4$. For a fixed graph the blocks are independent, giving success probability exactly $(1-\delta_s)^t$. There are at most $((2t)!)^2$ labelled square arrangements on fixed shores. The union bound in §5 now gives a universal list for these graphs of size at most

$$
\left\lceil (1+2\log((2t)!))(1-\delta_s)^{-t}\right\rceil .
$$

This is an extremal example for the specified tests. As graph instances the squares are easy to recognize and solve directly.

## 7. Two small alphabets and a single positive weighting

A different product illustrates why correcting every sign can be unnecessarily expensive. Take $k$ independent copies of the complete three-by-three board. Allow each board to keep an arbitrary subset of its edges. Test the ordinary determinant. For multipliers in $\{-1,1\}$ the sharp exponential list-size base per board is $3/2$. For $\{-1,0,1\}$ it is $5/4$. In contrast **one fixed weighting** using 3 on diagonal positions and 1 elsewhere suffices.

To verify the claims, regard each board as a subset of the six permutations. Two permutations sharing one edge form an adjacent pair. There are nine such pairs, all realizable as the only two matchings by taking just their union. They are the nine pairs between the three even and three odd permutations. A singleton is realizable too.

* With signs only, the product of the six signed terms is negative because each edge occurs twice. If $e$ of the three even positions and $o$ of the three odd positions have negative term, then $e+o$ is odd. At least $e(3-o)+o(3-e)\ge3$ of the nine adjacent pairs cancel. Independent uniform adjacent pairs therefore give a lower bound $(3/2)^k$.
* Allow zeros and sample a uniform singleton with probability $2/5$ or a uniform adjacent pair with probability $3/5$. With no zero entries, a fixed test hits probability at most $2/5+(3/5)(2/3)=4/5$. Any zero entry kills two permutations and their common adjacent pair. Thus with a zero the probability is at most $(2/5)(4/6)+(3/5)(8/9)=4/5$. Take products to obtain $(5/4)^k$.
* For a sign-only upper bound, make the three entries of a uniformly chosen permutation negative, the others positive. Up to a common sign exactly that permutation disagrees with the other five. This follows from the identity permutation by counting fixed points and then relabelling. The test misses only a two-element subset containing the distinguished permutation. Every nonempty subset is detected with probability at least $2/3$.
* For a second test, zero a uniformly chosen edge and make the four surviving terms agree. With position $00$ deleted, negate $11,22$ and use positive signs elsewhere. Relabel to handle other deletions. Mix the first test with probability $2/5$ and this second one with probability $3/5$. For a singleton the success probability is $2/5+(3/5)(2/3)$. For two elements it is at least $(2/5)(2/3)+(3/5)(8/9)$. Both are $4/5$. Any larger subset is always detected.
* The upper bounds on list size follow by independent products and the union bound over at most $63^k$ nonempty-subset products. The loss over the lower bounds is at most a factor $1+k\log 63$ before rounding.
* With diagonal 3 and off-diagonal 1 the signed terms are $27,1,1,-3,-3,-3$. No nonempty subset sums to zero. The product therefore never vanishes on these feasible instances.

These last statements concern ordinary matchings on product graphs. An exact red constraint that couples the boards can destroy the factorization. The upper bound in §4, in contrast, permits arbitrary coupling by the prescribed target.

## 8. Computation and verification scope

The [implementation](palette.py) uses fraction-free Pfaffian elimination, with simultaneous row and column pivots. The update is the four-index Pfaffian identity divided by the preceding pivot. In the skew Schur complement the four-index numerator is $a_{12}a_{ij}-a_{1i}a_{2j}+a_{1j}a_{2i}$. Successive scaled entries are Pfaffians on the previous pivot set augmented by the two current indices. Hence the divisions are exact. The code checks every remainder.

For a graph with $m$ edges and maximum absolute multiplier $W$, each red coefficient has magnitude at most $(mW)^h$. Evaluate the red variable at a power of two greater than four times this bound. Rounding off the lower digits and taking the centred residue recovers the coefficient exactly, including negative values. Bit lengths stay polynomial for polynomial-bit multipliers. For a nonzero coefficient, bisect the edges at the first vertex until a nonzero contribution fixes a single edge. Repeat after removing its endpoints and adjusting the red target. All returned edge IDs are checked. The implementation returns `unknown` on a zero coefficient.

[Palette.lean](../Palette.lean) checks the explicit integer construction and the local bounds used in §§2–3. It does not formalize the exposure argument, probability spaces, union bounds, graph constructions, asymptotic threshold or Python code. No finite test verifies existence of a uniform deterministic list.

### Replay the finite checks

These tests used CPython 3.13.17, standard library only, assertions enabled. Run in this directory.

~~~sh
python3 -B test_palette.py four
python3 -B test_palette.py random 170612 240
python3 -B test_palette.py ratios 64
python3 -B test_palette.py local 12
python3 -B test_palette.py square 6 6
python3 -B test_palette.py square 2 4
python3 -B test_palette.py signs
~~~

* All 729 labelled four-vertex absent/blue/red graphs gave 2,187 target queries. Another 240 seeded graphs of order 6 through 12 gave 1,320 queries including parallel edges and arbitrary signed multipliers. All 3,507 signed coefficients matched direct enumeration. The 1,467 nonzero values gave checked physical matchings. The other 2,040 calls made no decision.
* The alphabet of size 64 had 249,984 distinct ordered triple ratios. The size-12 test tried 300 coefficient choices, considering all right-hand constant offsets for each choice. These finite samples are separate from the general arithmetic proof.
* With six distinct primes, exactly 66 of 1,296 two-by-two tables were singular. The small binary-array check evaluated all 65,536 zero-one arrays of order four for the first random square. The withdrawal of already assigned rows and columns in later squares is handled analytically in §6.
* The three-by-three tests checked the local hit bounds on 19,683 ternary assignments including all 512 sign assignments. The upper-bound mixtures and the single positive weighting were checked on all 63 nonempty subsets of permutations.

For example, a nonzero target coefficient can be used without precomputing any sign plan.

~~~python
from palette import probe

edges = [(i, 3+j, 0) for i in range(3) for j in range(3)]
print(probe(6, edges, [1]*9, 0))
weights = [3 if i == j-3 else 1 for i, j, _ in edges]
print(probe(6, edges, weights, 0))
~~~

The two values are 0 and $-20$ in this vertex order. Both calls use the same feasible input.
