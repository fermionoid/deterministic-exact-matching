# From a prime pin bound to all matching residues and witnesses

> **Conditional algorithm proposal.** Target [EM-17](../../tasks/EM-17.md) at [c7d1e2e](https://github.com/fermionoid/deterministic-exact-matching/tree/c7d1e2e7f23a1e1a047b08f6b3491aee748b83ce). The proof uses the proposed [prime pin theorem](prime-pins.md) and the finite-group deletion algorithm of [holes, Theorem 1](../holes.md). Both are research inputs. The argument below does not independently verify their full proofs. See [the proof guide, §8](prime-guide.md) for the alternative route via [§38](archive/sections/038.md) and [the general-graph manuscript](archive/general_prime.md).

## 1. Claim and interfaces

Let $G$ be a finite loopless undirected multigraph with distinct edge IDs, binary signed integer labels $w_e$ and a prime $q$. Let $P$ be the explicit input bit length, including $q$. Define

$$
A_q(G)=\left\{\sum_{e\in M}w_e\bmod q:\ M\text{ a perfect matching of }G\right\}.
$$

**Conditional claim.** Given a computable uniform pin bound $f(q)$ as in the companion note and the deletion algorithm below, all of $A_q(G)$ and one actual matching per value can be produced deterministically in

$$
g(q)(P+2)^{O(1+f(q))}
$$

bit operations for a computable $g$. The running time is polynomial for each fixed prime. The proposed bound gives no uniform polynomial when the prime grows with the graph. Taking a prime large enough to distinguish integer red counts therefore leaves Exact Matching open.

We use two interfaces from [holes, §1](../holes.md) for the additive group $\mathbb Z/q\mathbb Z$.

* **Constancy.** Given a graph with a perfect matching, test whether every perfect matching has the same weight in the group.
* **Deletion.** Given such a constant-weight graph $H$ and at most $t$ deleted vertices $D$, compute $A_q(H-D)$ in $q^{O(1)}(P+2)^{O(t+1)}$ bit operations. Here $t$ plays the role of the deletion parameter denoted by $q$ in that theorem. Only the sets of values are needed.

The direct use of the group interface also covers $q=2$. Section 5 gives a separate derivation of the constancy test for odd primes and explains the scope of an integer-weight alternative.

## 2. Searching a single reference matching

Handle the empty graph by returning the empty matching at residue zero. For a nonempty graph first check for a perfect matching by ordinary matching. Return the empty table if none exists. With a binary vertex count and sparse edge list, compare the number of distinct incident vertices to the declared count before allocating a vertex array. This detects isolated vertices even in a very succinct declaration.

Choose any perfect matching $M$. For a budget $b$ enumerate $T\subseteq M$ with $|T|\le b$ in a fixed order. Let $S$ be the set of endpoints of $T$ and put $H=G-S$. The graph $H$ always has $M\setminus T$ as a perfect matching. Test constancy on $H$.

If all tests fail, return $\mathbb F_q$ as a candidate set. At $b\ge f(q)$ the contrapositive of the proposed pin theorem shows this answer is exact. At a smaller budget it is always a superset. The quantifier over **every supplied matching** is what permits searching just $M$. A bound allowing a freely chosen matching, as in [two-pins, §1](../two-pins.md), would instead allow enumerating all small extendable edge sets or endpoint sets.

If a test succeeds, stop the search and use §3. A successful test alone says nothing about whether the original graph misses a residue. For example, two vertices joined by $q$ edges with distinct labels have all residues, while pinning any edge leaves the empty graph.

## 3. Reopening the endpoints exactly

Write $t=|S|=2|T|$. Enumerate every even set $D\subseteq V(H)$ with $|D|\le t$. Form $J_D$ from $G[S\cup D]$ by forbidding all edges with both ends in $D$. For sets of residues write $A+B=\{a+b\bmod q:a\in A,\ b\in B\}$. Then

$$
A_q(G)=
\bigcup_{\substack{D\subseteq V(H)\\ |D|\le t,\ |D|\ {\rm even}}}
\bigl(A_q(J_D)+A_q(H-D)\bigr).
$$

For a matching of $G$, take $D$ to be the vertices outside $S$ matched into $S$. The remaining vertices in $S$ pair internally. Thus $|D|\le t$ and $|D|\equiv t\pmod 2$. The matching splits across the two indicated graphs. Conversely every matching of $J_D$ must match all of $D$ into $S$, so any two perfect matchings of the indicated graphs combine, with disjoint vertex sets and additive weights.

The first graph has at most $2t$ vertices. Enumerate its matchings by taking the first unmatched vertex and trying each physical incident edge to another unmatched vertex. The second graph is exactly the deletion query on the **original constant-weight** $H$. No assumption of constancy after deletion is valid in general. Keep edges of $H$ unused by its perfect matchings, since such edges can become usable after deletions. This is the reopening step in [holes, Corollary 2](../holes.md) expressed by the outside endpoint set.

## 4. Witnesses, unknown budgets and bit costs

For a known sufficient budget, run the set algorithm first. For each attainable value start afresh from $G$ and try deleting each physical edge. Keep the deletion precisely when the value remains attainable, using the set algorithm on the smaller graph. A previously indispensable edge remains indispensable under later deletions. At termination a target matching exists and every remaining edge must belong to it. Ordinary matching therefore supplies the witness. This costs at most $q|E|$ additional calls. Calls for sets never invoke witness extraction.

One can also adapt the increasing-budget idea of [fixed-group, §8.2](../fixed-group.md) to general graphs. This version needs no evaluation of the constants in [prime-pins](prime-pins.md).

1. Start at $b=0$. Permanently exclude any residue absent from the candidate set for the **original** graph at this budget.
2. For each unresolved candidate attempt the edge-deletion procedure at this same budget, starting from the original graph. Check the resulting witness against the original edge IDs, coverage and target sum. Keep verified witnesses.
3. A failed attempt, including reaching a graph without the requested matching, leaves the value unresolved. Increase $b$ and retry until all values have been witnessed or excluded.

At low budgets a false positive on a smaller graph can lead the search astray. Only a verified witness or absence from an original-graph superset settles a value. By $b=f(q)$ every set call, including those on residual graphs with newly chosen reference matchings, is exact. Even without the pin theorem, the procedure terminates by $b=|V|/2$ because pinning any entire matching succeeds. The proposed structural theorem supplies the fixed-prime polynomial bound. An existential bound alone would suffice for that fixed-prime conclusion, with effectivity needed for a stated computable parameter bound.

For a fixed budget, there are at most $(P+2)^{O(b+1)}$ choices of $T$, of $D$, and of edge sequences on each $J_D$, respectively, including the possibility of many parallel edges. The exponents add under nested enumeration. We have $t\le2b$, and all group sums can use bit vectors of length $q$ and naive pairwise addition. Reduction of the original signed labels and arithmetic on residues have polynomial bit cost in $P$ and $q$. The witness factor is polynomial in $q,P$. Summing through $f(q)$ or precomputing a sufficient budget is absorbed into $g(q)$. These costs include no enumeration over the magnitudes of the original labels.

## 5. Optional odd-modulus constancy test and integer lift

This section gives an alternative to the group constancy interface. For a nonempty graph $H$ having a perfect matching, let $\mathcal D$ be the rational span of all differences of perfect matching incidence vectors, $L$ their integral span, and $\Lambda=\mathcal D\cap\mathbb Z^{E(H)}$. Then

$$
2\Lambda\subseteq L\subseteq\Lambda .
$$

For the first inclusion use [Lovász's matching lattice theorem](https://doi.org/10.1016/0095-8956(87)90021-9) in the regular multigraph form stated in [On dyadic fractional packings of T-joins, Theorem 2.1](https://www.andrew.cmu.edu/user/gc0v/webpub/Tjoins.pdf#page=3). For $x\in\Lambda$, write it in a rational linear basis of actual matching vectors. Add sufficiently many copies of their sum to obtain an integral vector $y$ that is a nonnegative rational combination of perfect matchings. The multigraph with $y_e$ copies of each physical edge is regular of some integer degree $r\ge2$, and every odd cut has size at least $r$ by the same combination. The cited result gives twice its all-ones vector as an integer combination of matching vectors, allowing negative coefficients. Project copies back and subtract twice the added vectors. This expresses $2x$ as an integer combination of perfect matchings. At any vertex its degree is zero, so the coefficients sum to zero and the combination can be written using differences. The copied graph is used only in the proof.

Compute $\mathcal D$ by maintaining a span of actual differences from one reference matching. Take a rational basis of its orthogonal complement. Minimize and maximize each basis direction by ordinary weighted matching. A differing pair of optima supplies a new direction outside the current span. If all pairs agree, all differences belong to that span. Each increase raises rank, at most $|E(H)|$ times. Recompute orthogonal complements from the signed zero-one differences, so determinant bounds give polynomial bit length after clearing denominators.

Use the integer kernel of the final orthogonal equations to obtain a row basis $B$ of the **saturated** lattice $\Lambda$. For odd $q$ constancy is equivalent to

$$
Bw=0\pmod q.
$$

Indeed constancy annihilates $L$ modulo $q$, and multiplication by two is invertible there. The converse follows from $L\subseteq\Lambda$. Merely clearing denominators on individual rational basis vectors need not give a lattice basis.

If the test succeeds, saturation implies the rows of $B$ extend to a unimodular basis. Thus $B$ maps the integer column lattice onto its full target lattice. Solve over the integers

$$
Bx=Bw/q,\qquad w'=w-qx.
$$

The new weight is congruent on **every edge** and has exactly constant integer sum on complete perfect matchings, since $Bw'=0$. Integer kernels and solutions can be found with unimodular transformations by [Kannan and Bachem's polynomial-time normal form algorithms](https://doi.org/10.1137/0208040). Rank zero permits $x=0$. Edgewise congruence preserves every residual sum modulo $q$, even for matchings of $H-D$ which do not extend to $H$.

The division by two cannot be carried over to parity. For example, give weight one to the outer pentagon of the Petersen graph and zero to all other edges. The spoke matching $M_0$ has weight zero. The other five matchings each use one spoke and have weight two. Indeed three spokes would leave a pair of indices adjacent on both the pentagon and its complementary star, which is impossible. Each edge occurs twice among the six matchings. Consequently $(\sum_M\chi_M-6\chi_{M_0})/2$ belongs to $\Lambda$ and evaluates to five under $w$. No edgewise parity-preserving integer lift can annihilate it.

## 6. What the integer lift would still require

Applying the integer running time in [holes, Theorem 1](../holes.md) literally to $w'$ could incur a factor polynomial in the **magnitude** of its entries. Polynomial bit length alone does not control this. The direct algorithm above uses the finite-group statement. For comparison, here are checks for a related integer decomposition with residue-only tables. It uses a different normalization and state space from [holes, §§2–7](../holes.md). The latter uses marker weights $-h_e$ and degree demands, whereas the variant below preserves the parent's complete weight and uses prescribed edges associated with deleted vertices.

* In a barrier decomposition, each usable entrance $v$ of an odd component $U_i$ gives a fixed internal weight $a_v$ on $U_i-v$ by fixing an outside completion. If the parent complete weight is $W$, a proxy edge of weight $W-a_v$ preserves that complete weight in the child. Keep unusable cross edges for the parent transitions.
* A query here records a deleted set and a prescribed matching on surviving vertices. Each prescribed edge is associated injectively to a deleted vertex adjacent to one of its endpoints. If $d$ vertices are deleted, $b_0$ are in the barrier, $h_0$ matching edges are internal to the barrier, and $u_i$ counts deleted vertices in $U_i$ plus chosen entrances, then $\sum_i(u_i-1)=d-2b_0-2h_0$. Each $u_i$ is positive and odd. Thus only $O(d)$ components have excess entrances. The recorded associations matter when keeping a prescribed edge saves two deletions in a child.
* When a proxy port is freed and can change, remove and rematch the **entire** affected strongly connected component of the bipartite quotient. Its total corrected weight $C$ is fixed by vertex potentials, and the adjustment to the proxy answer is $C-W$. A free-port table cannot be read as the table for a prescribed entrance. For the other components, keep crossing physical edge IDs at each topological boundary and charge each edge only once.
* In a bicritical split with separator $a,b$ and internal shore weights $A_X,A_Y$, the new virtual edges have weight $W-A_X-A_Y$. Preserve parallel IDs and inherited prohibitions. At a three-connected bicritical leaf with constant integer weight, the [tight cut lemma](https://arxiv.org/abs/1512.08870) and the matching polytope imply the weight is a sum of vertex potentials. Indeed the average of all matching vectors is strict on every nontrivial odd cut and positive on every edge. Thus the degree equations determine the affine hull. Feasibility after a deletion or prohibition then determines the total.
* Store tables once per node of a fixed decomposition. For a fixed boundary state, the value operations are union, independent sumsets and translation by fixed constants. Reduction modulo $q$ commutes with each operation. Choices of continuation must depend only on the boundary state. Under that condition one representative per residue suffices and no integer weight interval need be enumerated.

These checks explain the role of constant integer weights and the bit-cost issue. A standalone proof via this variant would also need the full state transitions, including the reassignment of prescribed edges when a child would otherwise exceed the deletion budget. Sections 1–4 rely only on the stated group interface. Neither a successful constancy test nor these decomposition checks establish the missing-residue pin bound.
