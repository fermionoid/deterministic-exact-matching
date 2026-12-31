# Algorithm guide and reproducibility notes

Three questions lead to different algorithms here. How much profit can we recover **without ever violating a cost budget**? Can we find **every exact red count** in subexponential time using ordinary matching and combinatorial arguments? What if **only the blue graph** has small width?

| Question | Main argument | What can be run |
| --- | --- | --- |
| [Hard budget, §333](archive/sections/333.md) | [General graphs](archive/hard_budget.md), with two successive compressions | Checks of the component arguments. There is no complete budget solver here. |
| [Matching porosity, §353](archive/sections/353.md) | [Overall algorithm](archive/porosity_algorithm.md) and five linked lemmas | [Full spectrum and witnesses](archive/porosity.py). The large-instance regime has an enormous threshold. |
| [Blue treewidth, §229](archive/sections/229.md) and [rank-width, §230](archive/sections/230.md) | [English proof of both bounds](blue-width.md) | [Treewidth solver](archive/blue_slots.py), plus separate rank decomposition, shortcut and reduction checks. |

The archived mathematical drafts and review notes are in Chinese. This guide explains how to follow the proofs, with the detailed estimates in the linked files. The shorter [cut and repair note](other-methods.md) gives two useful arguments in English. These results are separate from [prime pinning](prime-pins.md). They are research proposals for review. All tests and reviews below are internal. There is no claim of priority or external verification.

Throughout, $P\ge2$ denotes explicit input bit length. Graphs are finite and undirected. Ordinary matching calls that optimize an objective over perfect matchings must first enforce perfect cardinality. In particular, a cheap incomplete matching is never a feasible answer.

## 1. A hard cost budget and additive profit error

Give each edge signed rational cost $x_e$ and profit $y_e$. Let $b_0$ be the rational budget and $\tau>0$ the rational tolerance. First minimize total cost to test feasibility. On a feasible instance let

$$
R=\max_M y(M)-\min_M y(M),\qquad
Y_*=\max_{M:\,x(M)\le b_0}y(M),
$$

where both extrema defining $R$ range over **all** perfect matchings. The [claim in §1](archive/hard_budget.md) is deterministic bit time $P^{O((1+R/\tau)^{28})}$ for a perfect matching $W$ satisfying

$$
x(W)\le b_0,\qquad y(W)\ge Y_*-\tau.
$$

The budget and cost span do not enter the exponent. A large unrestricted profit span can still make the bound weak. For $R\le\tau$, use a minimum-cost perfect matching. Otherwise divide profits by $R$, put $\eta=\tau/R$ and set $\xi=\eta/32$. All subsequent errors are in this normalized scale.

### 1.1 What survives a restriction

Read [hard budget §§2 and 7](archive/hard_budget.md) first. Maintain a set of fixed edges and a list of independent residual blocks. Keep one cost inequality for the whole instance, including the fixed edges. Each block carries two feasible minimum-weight perfect matching duals, one for each sign of profit. Write their vertex prices as $a_v^\pm$ and odd-cut prices as $z_F^\pm\ge0$. Define

$$
H_v=-a_v^+-a_v^-,\qquad z_F=z_F^++z_F^-,\qquad
B(S)=\sum_{v\in S}H_v-\sum_F z_F\,\mathbf 1[|F\cap S|\text{ odd}].
$$

For an internally matchable $S$, restrict each cut to $F\cap S$, retaining its price only if the intersection is odd. Dropped prices can only relax the surviving edge inequalities. The two dual lower bounds give a profit span at most $B(S)$, hence $B(S)\ge0$. For disjoint parts, parity of a sum is at most the sum of the parities. Thus the sum of the child bounds cannot exceed the parent bound, including when pairs of vertices are fixed and removed. Restrict the **immediate parent's** certificates at every step. Initially optimal duals make the total bound exactly one.

### 1.2 Why the two compressions preserve a near optimum

The execution order is [§6, then §5, then §§3–4, then §6.3 in reverse](archive/hard_budget.md). The order in which the arguments are proved is different.

1. **Mark a laminar family.** For one sign of profit, each matching's excess over the dual bound includes $\sum_F z_F^\sigma(|M\cap\delta F|-1)$ and nonnegative edge slacks. This excess is at most one. On each path in the odd-set inclusion tree, mark price intervals hit by a common offset on a grid of step $s$. Averaging over offsets bounds the marked excess crossing count by $1/s$ for some offset for that matching. Enumerate offsets at breakpoints and guess the exceptional cuts and all their crossing edges. See [dual construction and layer selection, §§2–3](archive/true_gap.md).
2. **Keep the actual face.** After fixing those edges, the remaining marked cuts have crossing requirements zero or one. Use the minimum of the sum of crossings to enforce the parity lower bounds simultaneously, and discard edges outside the resulting face. Retain the equalities. In $K_6$, every edge has a completion crossing a fixed three-vertex shore once, yet three disjoint crossing edges violate that equality. The support graph alone would admit them.
3. **Find a center.** On a cut crossed once, the physical crossing edge is its label. Once fixed, the two sides complete independently because of laminarity. Compute each side's conditional profit span on that face. If a chosen label has both spans greater than $\xi$, enumerate the cut and label, fix the edge and split. For component spans $r_i$, the potential $\sum_i(r_i-\xi)_+$ drops by at least $\xi$. The two independent spans sum to at most the old one, and each side pays a deduction of at least $\xi$ in total even if split further. Allow a stop branch at each step. On the branch tracking an optimum, orient the remaining tree edges toward a side whose conditional span exceeds $\xi$, leaving the others unoriented. There is no bidirected edge, so a sink exists. Guess the sink in each component whose span exceeds $\xi$. There are at most $1/\xi$ such components. Elsewhere any center works. Allow only labels with outward span at most $\xi$ on each incident cut.
4. **Make an ordinary matching instance.** The components adjacent to the center, including the parent side when present, and the center's remaining singleton vertices form odd bags. Each bag must use exactly one external edge. Fixing those edges makes the internal choices independent. At each label the possible internal profits have span at most $\xi$. With $m$ vertices at stage entry, use a grid from the minimum profit at spacing $\xi/(m+1)$. At each level minimize cost over convex combinations of legal internal completions with at least that profit. The two-dimensional projection allows an optimum supported on at most two completions. Taking the grid point just below an actual choice never increases cost. The combined loss over at most $m$ bags is below $\xi$. Make parallel edge options by adding both endpoint packages to the physical edge.
5. **Protect the first dual during the second compression.** For the current sign, project odd sets by parity in each bag. A nontrivial surviving chain between marks has price at most $s$. For the second sign, a second naive projection could lose the first bound. [The construction in §§5–6 of the span proof](archive/true_gap.md) replaces each bag by a bipartite graph indexed by the older laminar family. Subtree side imbalances encode intersection parities. Attach each external edge at its actual endpoint layer. Internal edges have zero cost and profit. The resulting certificates have total incident odd-set price at most $2s$ per vertex. The inequalities hold for each packaged completion and hence for their mixtures. A compressed matching expands fractionally to a convex combination of earlier matchings, so the global profit range remains controlled.

**The budget is shared during expansion.** Lock the physical edges selected at this stage. Give each bag one mixing variable for its two recorded completions. Across **all** components maximize total profit over the box subject to one inequality that total cost is at most the cost of the compressed solution. Its original mixture is feasible. An extreme point has at most one fractional coordinate, since two interior coordinates would permit a nonzero feasible perturbation in both directions preserving the cost. Choose the cheaper endpoint there. Cost cannot increase and lost profit is at most $\xi$.

For example, nine bags with options $(0,0)$ and $(1,1)$, each mixed halfway, have combined cost $4.5$. Individual cost limits of $0.5$ force profit zero. A single limit of $4.5$ permits profit four. [The internal review, §1](archive/ultra_review_228.md) gives a version on the actual grid. Expand in reverse order, including first-stage packages fixed by later branching. Rounding those packages early breaks the shared-budget argument.

### 1.3 Removing large vertex prices

Write $d_v=\sum_{F\ni v}z_F$. The next stage needs $|H_v|+d_v\le u$. Even after the two compressions only $d_v\le d=2s$ is guaranteed. With $T=u/10$ and $d=T^2/100$, use [the auxiliary dual and closure cut, §§3–4](archive/shallow_dual.md) and [the threshold integral, §§2–3](archive/general_gap.md). Absorb singleton prices before applying the active-vertex formula.

The resulting threshold lies between $2T$ and $3T$, with ambiguity at most $2d$ on either side. In the high set every negative vertex must match a high positive vertex. The excess $E$ of high positives over high negatives lies in $[0,1/T]$. Every perfect matching therefore uses exactly $E$ units when charging one per edge leaving the high set and two per positive-positive edge inside it. Enumerate these edges, fix their endpoints and forbid the others of these kinds. The low side meets the desired bound. The high remainder is bipartite. Apply [the vertex price grid, §2](archive/budget_assignment.md), fixing at most $\lceil 1/u\rceil$ grid crossings and translating the two sides of each surviving cell in opposite directions. This stage incurs no profit loss.

### 1.4 Where the one-sided guarantee enters

At a branch solve the budget relaxation over the product of the ordinary perfect matching polytopes. If the unconstrained maximum-profit face contains a feasible matching, take its cheapest member. Otherwise let $Y$ be the relaxation optimum and $\lambda>0$ an optimal budget multiplier. On the face maximizing $y-\lambda x$, the cheapest and most expensive matchings bracket the budget. Switch their difference cycles one at a time. Each cycle preserves the face objective, since an improvement in either direction would contradict optimality. Check equality at both endpoints, including a path of zero switches.

Otherwise take consecutive matchings $A,B'$ strictly straddling the budget. They differ on one cycle in one block. Subtract the block minima of $\lambda x-y$ to obtain a cost $c$ with minimum zero in each block. With fixed edges accounted for, every complete choice $J$ satisfies

$$
c(J)=Y-y(J)+\lambda(x(J)-b_0).
$$

Thus a feasible $J$ has $c(J)\le1$, while $y(J)+c(J)\le Y$ **implies** cost feasibility. Individual edge costs $c_e$ can be negative.

If $A$ lies within $\eta/2$ of $Y$, take it. Otherwise translate the changing block's profits by subtracting the vertex prices for the $+y$ dual at both ends. Translated edge profits lie in $[0,2u]$. Moving along the cycle with two vertices exposed yields a partial matching $N$ within $2u$ above the translated level $Y'-\eta/4$. For each odd cut hit by $N$, exempt one crossing edge. On an edge of $N$ charge the two dual slacks and the unexempted crossing prices, giving score $r_e\in[0,2u]$. Put half of this score at each endpoint and zero at the exposed vertices. The [two-exposed-vertex estimate, §2](archive/small_dual_gap.md) gives

$$
|y'(J)-y'(N)|\le 2f(J)+4u,\qquad
f(J)=\sum_{e\in N\setminus J}r_e.
$$

The penalty $f$ is linear on perfect matchings. Charge each edge outside $N$ the sum of its endpoint masses. Minimize $c+f$ in the changing block, retaining $A$ elsewhere. For $\rho=\eta/1000$ and mass upper bound $H=2$, a value below $\rho H$ gives both $y(J)\ge Y-\eta/2$ and $y(J)+c(J)\le Y$. The latter is the crucial direction for the hard cost constraint.

### 1.5 If repair is expensive

The [weighted cut lemma](archive/weighted_budget_cut.md) uses the [budget cut proof](archive/budget_cut.md) and its [anchored square identity](archive/anchored_square.md). In the expensive case it lists cuts with mass at least $b=10^{-60}\rho^6 H$ on each side, crossed at most $K=\lceil10^{17}\rho^{-2}\rceil$ times by each of $A,B'$. **For every** matching $W$ of $c$-cost at most $H$, **some** listed cut also has at most $K$ crossings of $W$. The cut can depend on $W$. Use total actual mass minus shore mass for the opposite side. Replacing this total by the upper bound $H$ can admit an empty side.

To audit the list construction, follow the two duals for $c$ and $c+f$, then the two rounds of grouping in [§§2–5](archive/budget_cut.md). The estimates in §§6–7 force separated absolute vertex prices on significant parts of the cycle. The anchored square bound controls variation across matching edges after correcting for odd-set loads. Averaging a threshold of this corrected square and listing all intervals between consecutive breakpoints gives the cuts in §§8–9. The weighted version controls three matchings together. The enumeration exponent is $O(\rho^{-2})$. Use the corrected scale $10^{-16}\rho^2 H$ for the direct cut test.

A mass-balanced split alone need not decrease the inherited certificate bound. In [hard budget §3.3](archive/hard_budget.md) the monotone superadditive quantity used to force progress is

$$
J(S)=\sum_{e\in N[S]} b_e+
\sum_F 2z_F\left\lfloor |N[S]\cap\delta F|/2\right\rfloor ,
$$

where $b_e$ is the sum of the two edge slacks. It agrees with $B$ on the endpoints of $N[S]$. Hence $|J(S)-B(S)|\le u(|N\cap\delta S|+2)$. Prefer exempting edges internal to the accumulated set when recomputing the masses. Until $J$ reaches $\gamma=b/20$, a newly chosen shore of low $J$ brings at least $\gamma$ new score outside the old internal edges. The sum of the per-edge upper bounds across all exemption choices is at most twice the original total score. Consequently $L=\lceil100/\gamma\rceil$ trials suffice. Either use a split with both $J$ values large or partition by successive new portions of the accumulated set and its complement. Enumerate every eligible cut at each trial and then the at most $LK$ crossing edges of the unknown matching. One branch preserves it.

After those edges are fixed, every child certificate bound is at most the parent's minus $\gamma/2$. The sum of child bounds cannot increase. Thus $\sum(B-\gamma/2)_+$ over blocks decreases by at least $\gamma/2$ per split. The repair loss is paid only at the terminal branch tracking an optimum. It does not accumulate down the recursion.

**Accounting.** The two forward and two backward losses plus the terminal error give $4\xi+\eta/2\le\eta$. The choices $u=\gamma/(10^5LK)=\Theta(\eta^{14})$ and $s=(u/10)^2/200=\Theta(\eta^{28})$ make the layer enumeration dominant. The two compression stages use $P^{O(1/s+1/\xi)}$ branches each. The high-price step costs $P^{O(1/u)}$ and the final recursion costs $P^{O((L/\gamma)\rho^{-2})}$. Costs for the multiplier calculation are recomputed from the branch input. Multipliers are never recursively promoted to new edge costs. [Hard budget §7](archive/hard_budget.md) and [the internal review](archive/ultra_review_228.md) discuss rational bit lengths.

For $x=y=$ red count and $b_0=r$, the algorithm approximates the best attainable count below or equal to $r$. Testing exact equality by integrality would need $\tau<1$ and the exponent could grow with the graph. [§8](archive/hard_budget.md) instead gives an exact application for independent integer edge intervals when a witness has a fixed fraction of the corresponding endpoint span as slack on at least one side.

## 2. Exact red counts by matching porosity

For $N$ vertices the [overall draft](archive/porosity_algorithm.md) proposes deterministic bit time

$$
2^{O(N^{442/443}\log^3(N+2))}P^{O(1)}
\ \subseteq\ 2^{O(N^{443/444})}P^{O(1)}
$$

to list all attainable red counts with a witness for each. This is a **weaker asymptotic bound** than the $2^{N^{o(1)}}$ bound in [Goel's preprint](https://arxiv.org/abs/2612.04427), which uses permanent circuit lower bounds. The point of the argument here is to derive a subexponential bound from matching and cut arguments. The comparison uses the stated bound in that preprint. This guide does not verify its circuit inputs.

### 2.1 A recursive cut or an expanding union

For a current graph with a perfect matching, let $n$ be its order, $\ell=\lceil\log_2(n+2)\rceil$ and $h=\max(1,\lfloor n^{1/443}/\ell^2\rfloor)$. Write $\mu(S)=\max_M |M\cap\delta(S)|$. The [mixing lemma](archive/porosity_mix.md) returns either a nonempty shore $S$ of size $s\le n/2$ with $\mu(S)<s/h$, or at most $2^{20}h^3\ell^3$ perfect matchings whose multiset union has at least half the smaller shore size in crossing edges on every cut. Multiplicities count. See the [English proof, §1](other-methods.md) and [mixing review](archive/ultra_review_265.md).

For a cut, enumerate each crossing matching $D$ of size at most $\mu(S)$, including the empty matching. Remove its endpoints on both sides, forbid remaining crossings, and compute the two spectra recursively. Add their counts and the count in $D$. Every perfect matching induces exactly such a crossing choice. Conversely the three disjoint parts cover the graph. One witness per count per child suffices. After retaining one physical edge per pair per color this costs $n^{O(s/h)}$ choices.

The union case uses the four remaining lemmas below. Pruning, blossom bounds and nearest representatives are **existence arguments**. The executable searches enumerate small changes directly in the current graph.

### 2.2 From reserved vertices to a short augmentation

Add the two comparison matchings $X,Y$ to the expanding multiset, giving degree $d$ equal to its original number of matchings plus two. Each odd cut has at least $d$ crossing copies. If a nontrivial odd cut has exactly $d$, every matching in the union uses exactly one crossing. Contract its smaller shore by original vertex count. Expansion bounds the resulting odd block size by $b=2d$. Repeat. Each quotient edge retains its original identity and the matching that supplied it. A quotient perfect matching lifts by using inside each block the supplier's matching with the selected endpoint exposed. This is why two quotient edges with the same endpoints can have different effects.

**Pruning.** Reserve $p$ original vertices, mark their quotient blocks and their $X$-mates. The [core lemma](archive/porosity_core.md) deletes an $X$-closed set of at most $2Cp$ blocks, $C=10^6d^4$, under the size hypothesis used in [the switching argument, §2](archive/porosity_switch.md). If that hypothesis fails, the improvement thresholds below are impossible. The remainder either has two-way directed expansion after contracting matched pairs in a bipartite graph or has edge expansion $\tau_0=1/(100d)$ and the following additional inequality. For pairwise disjoint, mutually nonadjacent odd sets $B_1,\ldots,B_j$ of at most half the order, let $B$ be their union and $A$ its external neighbors. Then

$$
|A|-j\ge\epsilon\left(\sum_{v\in A}\deg(v)-|E(A,B)|\right),
\qquad \epsilon=1/(200d^2).
$$

The [pruning review](archive/ultra_review_266.md) follows the two cases. Small deficient families or small sparse sets can be removed with their mates because the boundary of the union of removals is charged to the initial deletions and a small fraction of later removals. A large deficient family forces most of the graph to lie between singleton odd sets and their neighbors. Removing the exceptional vertices and pruning deficient directed cuts gives the bipartite case.

**Augmentation.** For any matching leaving exactly two vertices free, the [augmentation proof](archive/porosity_augment.md) bounds the number of added edges by

$$
L=2000\kappa^7\ell,\qquad \kappa=2/(\tau_0\epsilon)=40000d^3.
$$

The important feature is independence from $p$. Two-way expansion supplies ordinary alternating reachability growth in the bipartite case. For the other case assign unit cost to edges outside the current matching. Follow the search dual with one or two roots, contracting only maximal blossoms of size at most $\kappa$ for the estimates. Section 3 truncates the two-root dual by elapsed growth at each base, preserving feasibility and a dual objective of twice the truncation height.

The crucial use of the odd-set inequality is [§4 of the augmentation proof](archive/porosity_augment.md). A contracted vertex of price above $\kappa$ has only negative-price singleton neighbors. Give every quotient edge initial mass $\epsilon$. For any family of deficient high-price vertices the available neighbor capacity minus demand is exactly the left side minus the right side of the preceding inequality. A flow therefore raises all high-price loads to at least one while keeping negative-price loads at most one. These auxiliary masses have no matching constraint at the other vertices.

This bounds total edge variation of the truncated prices. Integrating over levels while at most half the graph has been reached gives $\int_0^t N(v)\,dv\le12\kappa^7 N(t)$ for the one-root reached count $N(t)$. Within $S_0=100\kappa^7\ell$ units the search augments or can move the free vertex to at least a quarter of the graph. Repeat from the other free vertex. Unless already augmented this yields a distribution on matchings of cost at most $4S_0$ with each vertex exposed with probability at most $8/n'$ for remainder order $n'$. The double-root estimate in §6 bounds the sum of absolute vertex prices and blossom prices weighted by smaller shore size. A missed odd cut must separate the two exposed vertices. Averaging its price loss and the missing vertex prices over the distribution bounds the optimum by $L$. The [augmentation review](archive/ultra_review_267.md) covers this part of the dependency chain.

### 2.3 Switching in the original graph

In [the switch lemma, §§3–4](archive/porosity_switch.md), arrange the quotient difference cycles into positions, one $X$ edge and its two blocks per position. Charge the internal edges and one outgoing matching edge for each of $X,Y$, keeping a position even when the two outgoing edges agree. For binary profit $c$, the differences $g_i$ sum to $c(Y)-c(X)$ and satisfy $|g_i|\le b$.

Switch a run of $s$ available positions. A whole cycle needs no repair. A proper segment replaces $s$ reference edges by $s-1$ comparison edges and exposes precisely two blocks. Augment inside the pruned graph. Only the at most $2L$ blocks touched by added edges may need different internal fillings. On lifting, at most $2b(s+L)$ original vertices change, and profit increases by at least $\sum g_i-4b(L+1)$ over the run. The reserved vertices remain fixed.

Put $\rho=1/h$, $a_0=10b(L+1)$, $a=20b(L+1)h$, $R_0=2b(a_0+L)$ and $R=2b(a+L)$. The letter $R$ now bounds a cycle length in vertices. Averaging runs and charging the tails cut off by deleted positions gives two consequences, also examined in [the switching review](archive/ultra_review_268.md).

* With profit indicating membership in $Y$, if $|Y\setminus X|>4bC(p+1)(a_0+1)$ there is an $X$-alternating cycle on at most $R_0$ vertices bringing $X$ closer to $Y$.
* With red count as profit, if $w(Y)-w(X)\ge\rho n$ and $bC(p+1)(a+1)\le\rho n/4$, an improving cycle exists on at most $R$ vertices.

In either case take a strictly improving component of the symmetric difference with the lifted matching. Both conclusions allow the same reserved vertices to be avoided.

### 2.4 One modulus chosen after the cycles

The [proximity argument](archive/porosity_center.md) uses

$$
J_q=4bC(qR_0+1)(a_0+1),\qquad J=J_R,\qquad K=4J+2R+2.
$$

Fix any $X$ and choose a matching nearest to it in a specified attainable residue class modulo $q$. If its distance exceeds $J_q$, use the first switching consequence with this nearest matching held fixed as the reference. Find $q$ disjoint cycles each strictly reducing its distance to $X$. Previously found cycles reserve at most $qR_0$ vertices. Two of the $q+1$ prefix sums of red increments agree modulo $q$. Flipping the intervening cycles preserves the residue and strictly improves the distance, a contradiction.

For a target $r$ at least $2n/h$ from both extrema, check

$$
h(J+R)\le n,\qquad 4hbC(R^2K+1)(a+1)\le n.
$$

Start at the minimum and repeatedly improve toward the maximum until $J\le r-w(X)\le J+R$. Now hold $X$ fixed. Find $RK$ disjoint improving cycles, reserving at most $R^2K$ vertices in the process. At least $K$ have a common gain $u\in[1,R]$. Only now select $u$ as the modulus. Enumerate matchings differing from $X$ by at most $J_u$ edges of $X$, looking for residue $r\bmod u$. Proximity certifies a negative answer if none exists.

For any matching $Y$ found, $0\le r-w(Y)\le2J+R$ and $u$ divides this gap. At most $2J$ vertices have changed incident edge. At least $K-2J$ cycles are untouched, enough to flip exactly $(r-w(Y))/u$ of them. See [the proximity review](archive/ultra_review_269.md). The argument needs no procedure for solving a general modular matching problem.

### 2.5 Endpoints, the threshold and unbalanced recursion

Near the lower extreme $w_-$, a reachable count $r$ is at most the $(r-w_-+1)$-st distinct weight. [El Maalouly et al., ESA 2025, Theorem 9](https://drops.dagstuhl.de/storage/00lipics/lipics-vol351-esa2025/LIPIcs.ESA.2025.19/LIPIcs.ESA.2025.19.pdf#page=8) lets us fix at most $2(r-w_-)$ edges and take a minimum completion. Enumerate those choices and check the result. Reverse colors at the upper end. [The overall draft, §2](archive/porosity_algorithm.md) gives a direct proof using the tight constraints at the average of all optima.

If the two threshold tests fail in the expanding case, the solver uses a subset table. Why is this consistent with the asymptotic bound? From $d=O(h^3\ell^3)$ and the formulas in §§2.2–2.4 we obtain $R=O(d^{23}\ell h)$, $J_q=O(d^{50}\ell^2q)$ and $R^2K=O(d^{119}\ell^5h^3)$. The larger left side is $O(d^{146}\ell^6h^5)=O(h^{443}\ell^{444})$. For sufficiently large $n$ this is $O(n/\ell^{442})=o(n)$. The fallback is therefore confined to an absolutely bounded range, albeit an extraordinarily large one. Above the threshold the expanding case costs $n^{O(1+n/h)}$ times a polynomial in input length.

At cut nodes the child sizes sum to at most the parent size. On a root-to-leaf path count a final expanding node as $s_i=n_i$. Since $n_{i+1}\le n_i-s_i$,

$$
\sum_i s_i/h_i\le 2\lceil\log_2(N+2)\rceil^2\int_0^N x^{-1/443}\,dx.
$$

The product of branching factors along any path is therefore at most $2^{O(N^{442/443}\log^3(N+2))}$ including the local search factor at the end. To account for both children even when $\mu=0$, assign each node mass equal to its order divided by the product of its ancestors' numbers of crossing choices. Total mass per depth is at most $N$, and depth is at most $N$. Empty calls are charged to their parent. This yields the claimed bound. [The overall review](archive/ultra_review_270.md) checks this accounting. The crossing count, proximity radius and number of fixed edges can all grow, so the proof gives no polynomial-time guarantee.

## 3. Reproducing the algorithms and checks

Run the following commands **from this guide's directory**, changing into the archive once. Use Python 3.11 with assertions enabled. The blue-width and budget checks use the standard library. The porosity programs also import NetworkX. The reported runs used CPython 3.11.15 and NetworkX 3.2.1. The commands use an environment where that dependency is already available. The flag `-B` suppresses bytecode caches.

~~~sh
cd archive
python3.11 -B - <<'PY'
import sys
import networkx as nx
from blue_slots import decide, witness
from porosity import Graph

print(sys.version.split()[0], nx.__version__)
edges = [(0, 1, 0), (2, 3, 0), (0, 2, 1), (1, 3, 0)]
for k in range(3):
    print(k, decide(4, edges, k), witness(4, edges, k))
table = Graph(4, edges).solve()
print({k: sorted(table[k]) for k in sorted(table)})
PY
~~~

Both interfaces take vertices numbered from zero and triples of endpoints and a red bit. Witnesses use **indices in the original edge list**. The example has exactly two perfect matchings. Its run produced

~~~text
3.11.15 3.2.1
0 True [0, 1]
1 True [2, 3]
2 False None
{0: [0, 1], 1: [2, 3]}
~~~

### 3.1 Blue treewidth

The [English treewidth proof](blue-width.md) and [original proof](archive/blue_width.md) describe a general coefficient extraction procedure. The [implementation note](archive/blue_slots.md) details three changes.

* [Tree construction](archive/blue_tree.py) enumerates three-way partitions of a set of $3b+1$ designated vertices and solves vertex separator problems by flow. A centroid bag guarantees success by $b=t+1$ for blue treewidth $t$. The resulting tree is balanced along heavy paths. [Region tables](archive/blue_regions.py) store the unique optimum and sign with at most one subtree removed and prescribed boundary states.
* [Template generation](archive/blue_slots.py) assigns each branch to its leftmost marked leaf. Each other leaf is the leftmost leaf of a right subtree exactly once. Match the two records of that subtree's root identifier and state in equal and opposite fields, then match the blue-edge bit vector. A true optimum has a canonical numbering by the positions of the smaller red endpoints. False descriptions can use all $k!$ bijections, so the bound on their number per **unordered** matching includes this factor. In [a six-vertex check](archive/ultra_check_81_slots.py) the bound without it was 73,664 against 74,816 raw descriptions.
* [Pfaffian evaluation](archive/blue_pf.py) uses commuting square-zero generators for slots and integer coefficients. Only the fingerprint exponent is reduced. For the standard paired skew matrix $J$, let $C=J^{-1}A$ and $g(t)=\operatorname{Pf}(J+tA)$. Differentiating $g^2=\det(I+tC)$ gives

$$
2t g'(t)=g(t)\sum_{i\ge1}(-1)^{i-1}\operatorname{tr}(C^i)t^i.
$$

The coefficient recurrence divides exactly by $2i$ in the underlying free abelian group. The coefficient at degree $n/2$ is the desired Pfaffian. A nonzero extracted coefficient at any modulus suffices to accept. A zero result at one modulus is inconclusive. The code tries modulus one, then exact exponents with an 8,192-entry limit per restricted table. Overflow sends a template to the multiple-prime procedure. An exact zero can discard a template because every correct description contributes positively. For a fixed maximum-score matching, at most $A$ false descriptions each pass at most $B$ primes when the nonzero fingerprint has magnitude below $2^B$. The correct description contributes on all $2AB+1$ primes. This bound can be very expensive.

For $0<n\le3k$ the public decision function instead uses a subset table of reachable counts. The all-blue case uses the region table. Witness recovery tries successive edge deletions. The [proof review](archive/ultra_review_79.md) and [implementation review](archive/ultra_review_81.md) refer to different stages. The latter records an earlier recursion failure and slow negative instances. The current code uses iterative shape construction and explicit stacks, with regressions for these examples.

~~~sh
python3.11 -B check_blue_slots.py
python3.11 -B ultra_check_81_trees.py
python3.11 -B ultra_check_81_slots.py
python3.11 -B ultra_check_81_pf.py
~~~

| Check | Observed in the rerun |
| --- | --- |
| [Main comparisons](archive/check_blue_slots.py) | 299 instances, 999,884 raw choices and 2,105 coefficient comparisons at modulus two. Full template decisions ran on 176 positive and 112 negative instances. Another 1,350 subset comparisons passed. |
| [Trees](archive/ultra_check_81_trees.py) | 15,552 cut tests and 69,156 feasible region entries, including 1,117 with competing choices. |
| [Slots](archive/ultra_check_81_slots.py) | 2,879,107 descriptions and 23,280 Pfaffian comparisons. The 160 sparse overflows were recorded separately. The API check covered all 4,096 four-vertex graphs with four possible color states per vertex pair. |
| [Pfaffians](archive/ultra_check_81_pf.py) | 924 direct expansions. On the 40-vertex example, exact mode overflowed and moduli one, two and three gave zero. Modulus five gave 19 nonzero scores. The forced negative test used 25 primes through 97. |

The last program also computes the prime budgets for slow examples. It does not run billions of prime trials. The subset fallback now handles those specific inputs at the public entry point.

### 3.2 Blue rank-width

Read [the reduction](archive/blue_rankwidth.md), [the English proof, §7](blue-width.md) and [the rank-width review](archive/ultra_review_80.md). The English proof uses the double-exponential parameter dependence of the cited rank decomposition algorithm. The final bound absorbs it. The review also gives an alternative cut-rank construction. The code below checks parts of the reduction separately. There is no integrated rank-width solver in this set of scripts.

~~~sh
python3.11 -B ultra_check_80_rank.py
python3.11 -B ultra_check_80_shortcuts.py
python3.11 -B ultra_check_80_slots.py
~~~

* [Rank](archive/ultra_check_80_rank.py) tests the alternative construction on 96 graphs with exact widths, including 480 minimizations, then exercises width-one examples separately.
* [Shortcuts](archive/ultra_check_80_shortcuts.py) checked 44,827 minimum-change completions and 1,443,718 cut classes. For each feasible deletion set use a completion minimizing symmetric difference from one maximum blue matching. The same completion must satisfy the bounds on every cut simultaneously.
* [Slots](archive/ultra_check_80_slots.py) compares deletion feasibility in the original and constructed graphs, with 294 positive and 201 negative comparisons. The separate $K_{28}$ case has three positive lower bounds of two, 3,096 gadget vertices and largest bag size 198. Decoding must restore the lower bounds.

To use the reduction for a witness, retain the original red edges between the leaf slots, solve the constructed instance, and use the selected red endpoints to recompute a blue completion in the original graph. Deletions for self-reduction belong on the constructed graph. Arbitrary blue-edge deletion can increase the original rank-width.

### 3.3 Budget components

~~~sh
python3.11 -B check_budget_center.py
python3.11 -B ultra_check_228_round.py
python3.11 -B ultra_check_228_tree.py
python3.11 -B ultra_check_228_score.py
~~~

The [center check](archive/check_budget_center.py) recorded 7,414 label independence tests, 2,578 joint roundings and 304 genuinely fractional bags. The separate [rounding](archive/ultra_check_228_round.py), [tree](archive/ultra_check_228_tree.py) and [score](archive/ultra_check_228_score.py) checks recorded 1,000 two-stage cases, 112,987 center reconstructions and 112,672 restoration inequalities respectively. These tests cover local operations. They do not exercise an entire run of the claimed approximation algorithm.

### 3.4 Porosity solver

~~~sh
python3.11 -B check_porosity.py
python3.11 -B ultra_check_271_audit.py
python3.11 -B ultra_check_271_stack.py
~~~

[The main check](archive/check_porosity.py) compared spectra and witnesses with exhaustive enumeration on 4,278 graphs. It recorded 40,142 shore checks, 8,503 endpoint tests and 1,854 neighborhood comparisons. **All 6,457 expanding calls used the subset fallback.** The separate 184-vertex example called the center routine directly on 46 disjoint four-cycles with instance-specific radii. It returned 49 positive and seven negative answers. The very large integer tests evaluate the parameter inequalities only.

[The supplementary audit](archive/ultra_check_271_audit.py) recorded 96 induced instances, 300 neighborhood checks and 190 endpoint checks. [The stack probe](archive/ultra_check_271_stack.py) returned from the subset, fixed-edge and rematching routines at orders 1,000 and 2,002. Its order-26 call with recursion limit 27 took the equal-extrema shortcut in this rerun. The probe catches recursion exceptions, so inspect its printed results. See [the implementation review](archive/ultra_review_271.md) for the earlier stack issue.

These runs check finite examples and specific code paths. They provide no performance evidence for the asymptotic expanding case, and they leave the proof of the general bounds to the mathematical arguments above.
