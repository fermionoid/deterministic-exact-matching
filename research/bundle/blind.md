# One assignment after all vertex names have changed

**Research draft for independent review.** Developed with Codex for @fermionoid on [Chao Xu's Exact Matching question](https://chaoxu.prof/pages/open-problems.html). This is a mathematical claim about particular families. The general problem remains open.

[Probe](blind.py) · [Independent elimination](eliminate.py) · [Test inputs](test_blind.py) · [Cross-checks](test_eliminate.py) · [Local Lean lemmas](../Blind.lean) · [Rank and its limits](rank-table.md)

## 1. What the algorithm sees

Take one of the [serial graphs](serial.md), forget the construction, permute the vertices arbitrarily, permute the physical edges and reverse either endpoint convention. The input consists of the number $N$ of vertices, the red and blue edge list and the requested count. We consider **bipartite** serial graphs. Recover the two shores by graph search. Changing their order, permuting within them, or transposing a component changes the determinant by at most a common sign. This observation matters. Reorienting arbitrary edges of a skew matrix on a general graph can change relative signs.

**Theorem.** Fix $N$ in advance. A single positive integer table, chosen on all pairs before seeing the graph, detects every feasible bipartite serial instance of this size for which some solution of the old target has an edge in no other solution of that target. There is no promise on infeasible instances. The table has rank at most two before restricting it to the input. No private edge, map of the switches, old graph, ordering of its edges or length parameter is supplied.

This includes all fourteen nonconstant colourings of the two-by-two board at old target one, at every length $q\ge 9$. Each feasible old permutation has two edges disjoint from the other permutation. The earlier [45-entry table](transfer.md) uses two values and the original numbering. The table here changes **all** entries and can have quadratically many values. These are different resources.

## 2. The table

Take distinct primes $p_v$ in a single interval $[A,2A)$, with $A>N+1$. A doubling search and sieve use a polynomial range by the prime number theorem. Put

$$
L=\prod_{v=1}^N p_v,\qquad W_{uv}=p_u p_v+L.
$$

The table has $O(N\log N)$ bits per entry. It is a sum of two outer products, including the constant table. A rank-one table can only multiply every perfect matching by the same scalar, so rank two is best possible when the unit sum vanishes.

Write $P$ for the signed sum of products of edge multipliers at the requested red count, using the determinant sign. Let $H_j(X)$ be the coefficient of $z^j$ in $P(1+zX)$. Introduce

$$
F(Z)=P((p_up_v+Z)_{uv})=
L\,P((1+Z/(p_up_v))_{uv}).
$$

The identity holds term by term because each matching covers every vertex once. The coefficients $f_j=[Z^j]F$ are integers. If $f_i=0$ for $i < d$ and some prime dividing $L$ does not divide $f_d$, then $F(L)$ is nonzero. Indeed $F(L)/L^d=f_d+Lz$ for an integer $z$.

## 3. How a private edge survives cancellation

Use the notation of [the construction](serial.md#3-serial-composition). There are $m$ original edges, $H=h+1$ real pairs including the anchor in a fully active copy, and $q$ switches per chain in A versus $q+1$ in B. Put $d=qH$. In an active switch the two completions use the square with rows $a,b$ and columns $c,e$. Its determinant is

$$
(p_ap_c+Z)(p_bp_e+Z)-(p_ap_e+Z)(p_bp_c+Z)
=Z(p_a-p_b)(p_c-p_e).
$$

For each old solution $M$, write $S_M$ for the $d$ active A squares including the anchor squares, and $U_M$ for their union of vertices. The squares in one such selection are vertex-disjoint. We claim that all terms of degree below $d$ vanish and that

$$
f_d=C\sum_M \epsilon'_M
\left(\prod_{v\notin U_M}p_v\right)
\prod_{(a,b;c,e)\in S_M}(p_a-p_b)(p_c-p_e),
\qquad C=(H+1)\,2^{(m+1)(2q+1)-d}.
$$

Here each $\epsilon'_M$ is a sign. To check this, group matchings by their outer choices. The [anchor and selector](adjacent.md#3-decoding-and-target-coverage) force a fully real copy at the target. Each active switch contributes at least one power of $Z$. At degree $d$ only A can be fully real, B must be entirely dummy, and the selector route is fixed. Every other factor must use its constant part. On the remaining vertices that part is the product of their labels, independent of all choices there. Thus the same splice cancellations, signed dummy magnitude $H+1$ and factors of two per inactive switch as in [the transfer computation](transfer.md#2-from-one-old-test-to-one-new-test) apply. In particular, vertices outside the squares cannot be dropped from this formula.

Choose one old solution $M_*$ with a private edge. In its A chain take a private vertex $v$ of the active square of any switch, for instance its internal row $x_2$. In every other term $v$ lies outside all active squares. Each such term contains the factor $p_v$. In the chosen term the remaining primes differ from $p_v$, every nonzero label difference has magnitude less than $A$, and $p_v$ divides neither $2$ nor $H+1$. Hence $p_v$ does not divide $f_d$. Section 2 proves the theorem. When no target matching exists every test gives zero.

The proof only needs the existence of the indicated private edge. The statement does not give a method to recognize that promise from an arbitrary input.

## 4. A second reason the same table works

Suppose instead that $d>0$, the lower degrees vanish after substitution, and

$$
H_d((x_ux_v)_{uv})=c\prod_{i=1}^{2d}\left(\sum_{u\in A_i}a_{iu}x_u\right)
$$

on disjoint nonempty vertex sets $A_i$, with nonzero integer coefficients, $\sum_u |a_{iu}| < A$ for every factor and $\gcd(c,L)=1$. Then the same table works. Each factor at $x_u=1/p_u$ is nonzero. Clear its denominators and reduce modulo any prime belonging to that factor. Only the summand with that denominator survives. Each factor has magnitude strictly below one. Because the supports are disjoint, multiplying the product by $L$ gives a nonzero integer of magnitude strictly below $L$. Multiplication by $c$ preserves nondivisibility by $L$, so $L$ does not divide $f_d$. The argument with $F(L)$ applies directly.

For example take the [interacting cells](response.md#4-an-interacting-family-with-a-high-first-nonzero-degree) with $b=1$ and a complete red bipartite graph on the terminal shores. Each one-by-one compressed determinant splits into two linear forms with coefficients of magnitude one. The scalar is a signed binomial coefficient whose prime divisors are at most $2st\le N$. Consequently the *same* table works simultaneously at every feasible count and every labelling. This example contains a complete bipartite graph of order $st$ on each side. The argument needs no private old edge.

## 5. Exact arithmetic versus the practical probe

The integer coefficient is computable in polynomial bit complexity. Interpolate the determinant in the red variable at $0,\ldots,N/2$. Determinant expansion bounds the bit lengths of all values and minors by a polynomial in $N$. A nonzero value permits [edge deletion and witness recovery](response.md#3-numerical-tables-and-certified-witnesses). A single modular evaluation can certify a yes but may miss a nonzero integer. The [sparse probe](blind.py) returns unknown on modular zero unless a separate size or degree bound excludes the target. On the blue complete three-by-three board every rank-two table gives zero, although there are six perfect matchings.

[Blind.lean](../Blind.lean) checks the two square identities, small differences, the divisibility implication for a sum with a single surviving product, and a local path identity. It takes the multiplicative property of a prime as a hypothesis. The graph expansion, the second criterion and the complexity analysis remain paper proofs.

## 6. Internal checks

The [record](table-checks.json) gives the full inputs and results for the three test drivers. For each row pass the kind followed by the present arguments in order $x,y,z,r$. The random seeds only permute inputs or generate small examples. The assignment is deterministic. These replays used CPython 3.13.17 with assertions enabled. Run from this directory.

~~~sh
python3 -B test_blind.py control
for start in 0 6561 13122
do
    python3 -B test_blind.py small "$start" 6561
done
python3 -B test_eliminate.py small 731 600
python3 -B test_blind.py large 12 9 2026121701
python3 -B test_eliminate.py raw 12 9 2026121701 412478
~~~

* We checked all 19,683 labelled three-by-three boards with each position absent, red or blue. The 78,732 residues at counts zero through three agreed with independent enumeration of bijections modulo 1,000,003. There were 25,500 positive certificates, 30,733 exclusions by size or degree, and 22,499 unknowns.
* A second program uses minimum-degree elimination of vertices, discarding products that repeat a vertex. It keeps an unsigned count, a witness, and two signed sums. Its signs come from reordering exterior products, with forgotten vertices stored before the live ones. On 600 small graphs, including parallel edges and signed weights, all 2,100 counts and both signed sums agreed with direct matching enumeration. The weighted sum was compared modulo 1,009.
* For $q=9$ we used the fourteen masks 1 through 14, in row-major bit order, with common permutation seed 2026121701. Out of fourteen shuffled graphs on 6,772 vertices, twelve gave a modular nonzero at 933. Masks 6 and 9 gave zero. For $q=16$ we repeated masks 1, 9 and 12 with seed 173963 on 7,332 vertices. Only mask 9 gave zero.
* On all seventeen graphs the second program, receiving just the raw graph and weights, reproduced the signed residues after the standard shore-order sign conversion. All unweighted target sums vanished. The ordinary counts were the old counts times $658\cdot 2^{5(2q+1)}$. In particular, the three modular zeros were independently confirmed infeasible. On each yes input the recovered physical edge list was checked for exact cover and exactly 933 red edges. For mask 12 at length nine it contains 3,386 edges and the weighted determinant residue is 412,478.

For the different, wider examples of §4 the same prime assignment at one field prime hit all 9, 73 and 129 feasible counts respectively on 24, 168 and 288 vertices. The largest board contains a complete 64-by-64 terminal rectangle. The [second record](partition-checks.json) gives the three prime runs of [test_partitions.py](test_partitions.py). Use the argument prime followed by 2 2, 6 6 or 8 8. These results are separate from the geometric powers used in the [rank tests](rank-table.md#6-checks).

The two methods for the seventeen serial graphs share the generated inputs and prime table. They use different coefficient computations. All seventeen graphs had elimination width four in the computed order. They illustrate cancellation, and are easy for the separate width-based algorithm. Its width guard returns unknown on wider orders.
