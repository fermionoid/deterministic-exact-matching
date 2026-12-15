# Bipartite perfect matchings outside a forbidden set of residues

> **Research draft · Awaiting independent review**
>
> This note studies [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). The general deterministic polynomial-time problem remains open.

[Implementation](forbidden.py) · [Enumeration tests](test_forbidden.py) · [Modulo three and two forbidden values](mod3.md)

Given a bipartite multigraph with weights in $\mathbb Z/m\mathbb Z$, ask whether some perfect matching $M$ satisfies $w(M)\notin B$. Write $t=|B|$ for the size of the forbidden set. We allow $m\ge1$ and binary-encoded inputs.

**Result 1.** For each fixed $t$, there is a deterministic polynomial-time algorithm when all prime factors of $m$ exceed $3^{t-1}$. For arbitrary $m$, a deterministic reduction leaves instances with modulus $q\mid m$, $q\le 3^{t-1}$. Recursive steps use fewer forbidden values or a smaller matching instance. For $t\le2$ the [modulo-three method](mod3.md) covers every modulus.

**Result 2.** If $B$ is a consecutive arc $\{a,a+1,\ldots,a+L\}$ with $3L<m$, the three inputs $m,a,L$ suffice for a deterministic polynomial-time algorithm even when $L$ is large.

These results concern avoidance. Encoding one exact red count by a modulus larger than the matching size usually requires forbidding $m-1$ values. The parameter bounds alone cannot do this uniformly.

**Follow-up.** The [fixed-group draft](fixed-group.md) covers all residual cases of Result 1, so the modulus can grow arbitrarily when $t$ is fixed. Section 6 explains how the code handles reduced instances. The [two-way compression for general abelian groups](small-support.md) also permits integer coordinates.

## 1. Why three-term relations suffice

A function $h:B\to\mathbb Z$ preserves three-term relations if for all $b_1,\ldots,b_6\in B$, with repetitions allowed,

$$b_1+b_2+b_3=b_4+b_5+b_6\pmod m\ \Longrightarrow\
h(b_1)+h(b_2)+h(b_3)=h(b_4)+h(b_5)+h(b_6).$$

For nonempty $B$ this includes two-term relations by adding the same term to each side.

**Lemma.** If every matching sum is in $B$, then $f(M)=h(w(M))$ is affine on the incidence vectors of perfect matchings.

One proof uses [Yamaguchi, Ogawa and Takemura, Theorem 2.1](https://www.keisu.t.u-tokyo.ac.jp/data/2013/METR13-05.pdf#page=5). Any two decompositions of an edge multiset in a complete bipartite graph into perfect matchings can be connected by steps replacing at most three matchings. Edge multiplicities are preserved, so no step uses an edge outside the multiset. This works for any simple bipartite subgraph. For parallel edges, forget the copy numbers, redistribute the corresponding copies at each step and finally exchange any remaining mislabeled copies between pairs of matchings.

Each step preserves the sum of the affected $f$ values. Clear denominators of a rational affine relation and move negative terms to the opposite side to get two decompositions of the same multiset. All rational affine relations are therefore respected. Since the incidence matrix is integral, $f$ has a rational affine representation. The empty graph is immediate.

One can also use [the deletion and gluing proof in Section 2 of the modulo-three note](mod3.md). The only possible three-against-three relation is on $K_{3,3}$ and follows directly from the three-term condition. Bipartiteness matters. In the [two-hub construction for general graphs](unbounded.md), the degree of the required relations can be arbitrarily large.

## 2. Constructing integer auxiliary weights

Find a reference matching $M_0$ and put $b_0=w(M_0)$. Reject if no matching exists. If $b_0\notin B$ we already have a witness. Delete unusable edges, contract the reference edges and orient the others from row to column. Give an arc $e:i\to j$ the original label minus that of the reference edge in row $i$, denoted by $g_e$. Treat reference edges as zero loops. Each weak component is strongly connected, since every usable arc lies on a directed cycle.

Choose a root per component, with simple paths $P_i$ from the root to $i$ and $Q_i$ from $i$ back. For each arc form the closed walks

$$P_i e Q_j,\qquad P_j Q_j.$$

Decompose each into simple directed cycles. Each cycle $C$ can be flipped separately from $M_0$, giving label $b_C=b_0+g(C)$. Accept immediately if any $b_C\notin B$. Otherwise, for the chosen decomposition of a walk $W$, put

$$H(W)=\sum_{C\text{ in the decomposition}}\big(h(b_C)-h(b_0)\big),\qquad
c_e=H(P_i e Q_j)-H(P_jQ_j).$$

**If every sum is forbidden**, the lemma provides a real affine representation. After subtracting the reference coefficient in each row, its cycle sums are $h(b_C)-h(b_0)$. The construction adds only a difference of root-path potentials to these real arc weights. Those potential terms cancel on every matching, giving

$$h(w(M))=h(b_0)+c(M).$$

Thus we obtain integer $c_e$ without first computing the real representation. The algorithm need not know whether every sum lies in $B$. Failure of any such necessary condition certifies existence of a matching outside $B$.

**Unconditional identity.** Suppose sampling has not found a witness and every sampled value $b$ satisfies $b-b_0=d(h(b)-h(b_0))\pmod m$. Then for every matching,

$$w(M)-b_0=d\,c(M)\pmod m.$$

Subtracting the original labels of the closed walks gives $g_e+g(P_i)-g(P_j)$. The path terms cancel on summation. This identity requires no three-term hypothesis.

## 3. Processing levels of a nonconstant auxiliary function

Order $B$ and fix the first value of $h$ at zero. Group all triples, with repetition, by the residue of their sum. Equating the sums of their $h$ values in each group yields homogeneous integer equations. If there is a nonzero rational solution, clear denominators to obtain a nonconstant integer $h$.

Construct $c$ as in Section 2. Minimize the auxiliary total $h(b_0)+c(M)$ and call its minimum $y$. If $y\notin h(B)$, some original sum escapes. Otherwise, on the minimum level recursively test avoidance of $B_y=\{b\in B:h(b)=y\}$. Bipartite matching duality says the optimal matchings are exactly the perfect matchings using only zero-slack edges. This gives an ordinary bipartite subproblem with $|B_y|<t$.

If the minimum-level test does not accept, branch on each positive-slack edge, requiring it and deleting its endpoints. Every higher matching is covered. Add its auxiliary weight to the fixed offset and continue minimizing with the same $c$. Keep only forbidden values whose $h$ values exceed $y$, subtracting the required edge's original label from each. The offset keeps the auxiliary levels indexed by the total before forcing that edge.

A subtle point is that finding a matching on the minimum level with original sum in $B\setminus B_y$ also suffices for acceptance. If every original sum were forbidden, its auxiliary value could not be $y$. Conversely, if all recursive checks reject, every matching is covered by some minimum-level subproblem and has its original sum in the corresponding forbidden set. Recover an actual witness by row-by-row self-reduction using the original decision test.

Each step restricts to a minimum level or requires a positive-slack edge, strictly reducing the number of retained forbidden values. The branching factor is at most one plus the number of edges. For fixed $t$ the work is an $O(t)$-th power of the input size. Linear algebra uses polynomial bit length.

## 4. Reducing the modulus when no nonconstant function exists

Translate $B$ so one element is zero and call the others $b_i$. Without a nonconstant $h$, the three-term system has full column rank. Choose $t-1$ independent rows to form a square matrix $A$. Each row is a sum of three vectors $e_i-e_j$, taking $e_0=0$ and the other $e_i$ as standard unit vectors.

The determinant expands into $3^{t-1}$ terms, each a minor of a directed incidence matrix with one column deleted, of value $0,\pm 1$. Thus

$$1\le|\det A|\le3^{t-1}.$$

In the original group the column $b$ satisfies $Ab=0$. Multiplying by the adjugate shows that $\det A$ annihilates every $b_i$. In a cyclic group, the subgroup generated by forbidden differences therefore has order $q$ dividing both $|\det A|$ and $m$. For multiple forbidden values $q>1$, which cannot happen if every prime factor of $m$ exceeds $3^{t-1}$. For one forbidden value just test whether every cycle sum is zero after normalizing at a forbidden reference.

In general take $g=\gcd(m,\{b-b_0:b\in B\})$ and $q=m/g$. Encode samples by $h(b)=(b-b_0)/g\bmod q$. If no witness was found earlier, the unconditional identity of Section 2 reduces the problem exactly to modulus $q$, weights $c_e$ and forbidden set $\{(b-b_0)/g:b\in B\}$ modulo $q$. Reject if the forbidden residues fill that subgroup.

For $t=2$ the only small orders are 2 and 3, handled by subgroup coverage and the [modulo-three algorithm](mod3.md). For $t=3$ the residual order is at most 9. The [Sidon and three-value argument](sidon.md) narrows this to orders 4 and 5 and also treats Sidon sets of arbitrary size. The [modulo-five analysis](five.md) leaves only order four. The program invokes the [modulo-four algorithm](mod4.md) in the cyclic case, avoiding exponential fallback for $t\le3$. For the noncyclic case see the [Klein four-group](klein.md).

## 5. Consecutive forbidden arcs without enumeration

Suppose $B=a+\{0,\ldots,L\}\pmod m$ and $3L<m$. Use as $h$ the representative in $[0,L]$ after subtracting $a$. Three representatives sum to a value in $[0,3L]$, so equal sums modulo $m$ are equal as integers.

After sampling, if no early answer was obtained, minimize and maximize the auxiliary total. An extremum outside $[0,L]$ certifies an escaping matching. If both are in range, the unconditional identity with $d=1$ places every original sum in $B$. No enumeration of the arc is required. It may wrap around zero.

## 6. Checks and implementation boundaries

Run `python3 -B -m unittest -v test_forbidden.py`. Independent recursive enumeration checks decisions and witnesses, including parallel edges and intervals wrapping through zero. Additional tests cover sparse Hungarian duals with negative weights, translated triples for $3\le m\le41$, order-three subgroups in composite moduli and large integer moduli.

For four or more forbidden values the default is `fallback="group"`. On a remaining reduced instance, if $q\le 2^n$ the program calls the [fixed-group algorithm](fixed-group.md) for all attainable values and compares them with the forbidden set. Otherwise use subset dynamic programming recording the columns used and the current residue after row $i$. In this case $2^n<q\le3^{t-1}$, so both state counts are bounded in terms of $t$. Both branches take polynomial time for fixed $t$. Here $n$ is the row count of the current subproblem.

Use `fallback=False` to stop after reduction and raise `ResidualCase` with the reduced instance. Setting `fallback=True` always uses subset dynamic programming on these residual cases and may take exponential time.
