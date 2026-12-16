# Recovering every attainable count with all pins imposed at the start

> **Research draft · Awaiting independent review**
>
> This note is part of our work on [Chao Xu's Problem 1](https://chaoxu.prof/pages/open-problems.html). The target is deterministic polynomial time. The search here can still take superpolynomial time.

[Main theorem in Lean](Recovery/Theorem.lean) · [Decoder rules](Recovery/Decoder.lean) · [Proof on paper](general-search.md) · [Rebuild](verify_recovery.py)

## 1. What the theorem says

Fix a finite simple undirected graph, a red or blue color on each edge, a vertex order, and a strict priority order at each vertex. Extend the priorities to all possible partners and number the vertices from zero. A *pin* fixes one matching edge and removes its two vertices. Set

$$
a\ge 4(L+1),\quad L\ge 1,\quad n\le 2^L,\quad
R=512a(L+1)^2,\quad p=R+1,\quad q=R+512a^2(L+1).
$$

The following number counts **edges**.

$$
K=\min\left(\lfloor n/2\rfloor,\ (2q-1)p+(p-1)q+
\left\lfloor\frac{(289L+1)n}{a}\right\rfloor\right).
$$

Choose a family of pieces on which complete lists of attainable local weights are available. It must include the small graphs and the regions of small odd parts defined in [Section 2](general-search.md#2-components-that-can-be-solved-separately). Fix any decoder satisfying the local rules below. Use this same decoder for every target.

**Theorem.** For every integer $r\ge0$, some trial with at most $K$ pins, one prefix length and one sign returns $r$ if and only if the graph has a perfect matching with exactly $r$ red edges. The pins of that trial are all imposed at the start. The choice of how to break ties at the last optimization is immaterial.

The formal statements are [`Recovery.exactSearch` and `Recovery.existsDecoder`](Recovery/Theorem.lean). The first quantifies over decoders. The second supplies existence under the stated condition on the family of pieces. Both statements use **incidence counts**. Pass $t=2r$ to `exactSearch`. Each edge contributes at both endpoints. The internal formula `pinLimit` counts endpoints and `edgeBudget` converts to $K$.

## 2. Where the unknown matching disappears

Read [`Report`](Recovery/Decoder.lean) before the existence proof. Its inputs are the graph, the two orders, the original and signed colors, the size parameter, the prefix cutoff and the criterion for listing a piece. It has no input for the target or a reference matching. It describes the set of numbers returned on an active domain.

- A nonempty piece respected by every local perfect matching can be taken out when a complete list is available. Add this list to the values returned on the complement by ordinary sumset convolution.
- Once no small or slot component remains, take the earliest surviving prefix vertex, if any. Choose its first edge admitting a perfect completion. Recurse with both endpoints removed and add the edge's score.
- In the same situation with no prefix vertices left, take an ordinary optimum. The signed color is the original red indicator for minimization or its complement for maximization. Return the original red score.

A component here is a component of allowed edges. Equivalently, it has no nontrivial subset closed under every perfect matching on it. The formal definition `Single` uses this latter condition. Inside `Search`, the pinned function need only specify the chosen edges on the pinned vertices. Extending it by fixed points everywhere else is sufficient.

For an attainable target choose a lexicographically first matching $M$. The main work is to construct a set of pins with a stronger property than successful decoding in one particular order. Write $D$ for the unpinned domain. For **every** subset $U\subseteq D$ closed under $M$, if $U$ is a single allowed component for its own perfect matchings and is outside the easy cases, the following holds.

1. If $U$ has a prefix vertex, $M$ uses the first feasible edge at the earliest such vertex of $U$.
2. Otherwise $M$ minimizes the signed cost on $U$.

This is the hereditary condition [`Plan`](Recovery/Plan.lean). It remains true when more pairs of $M$ are removed. A split of the original domain can persist even when further pins split each of its sides again. In particular, [`Slots.hereditary`](Recovery/Atomic.lean) proves that each surviving allowed component of a region of small odd parts is still easy. An odd part whose external user has disappeared must be isolated in any remaining component that meets it. With its user present, its intersection with a remaining component is odd.

[`selectsOnHard`](Recovery/Choices.lean) combines the condition over the components actually present. [`Report.recovers`](Recovery/Decoder.lean) proves that any run of the decoder then returns the remaining score of $M$. [`Report.sound`](Recovery/Decoder.lean) proves that every returned value is realized, including those from unsuccessful guesses of the description.

## 3. Proof map

| Step | Checked result | Source |
| --- | --- | --- |
| Separate the two objectives | Greedy selection and the integer zero-sum argument yield both short-exchange conditions. | [Balance](Recovery/Balance.lean) · [Reserve](Recovery/Reserve.lean) · [Prefix](Recovery/Prefix.lean) · [Objectives](Recovery/Objectives.lean) |
| Long augmentations | An approximate barrier follows from a lower bound on the cost of every perfect completion. | [Adaptive separator](Separator/Adaptive.lean) · [Bounds](augment-separator.md#8-charging-each-size-scale-across-all-restarts) |
| Price the split | Fix exceptional pairs. Count the independent small odd parts and bound the sizes of all remaining connected sets. | [Wall](Recovery/Wall.lean) · [Slots](Recovery/Slots.lean) · [Pinning](Recovery/Pinning.lean) |
| Use smaller graphs | Apply the separator on the active graph or after two deletions. Transfer the costs and the partition back. | [Induced](Recovery/Induced.lean) · [Transfer](Recovery/Transfer.lean) |
| Handle the absence of a split | Recover the earliest edge or bound the gap to a signed minimum by averaging over every starting vertex. | [Suffix](Recovery/Suffix.lean) · [Decision](Recovery/Decision.lean) |
| Reach exact optimality | Derive weighted rounding under the odd cuts. At most two pins per unit of gap suffice. | [Rounding](Recovery/Rounding.lean) · [Pool](Recovery/Pool.lean) · [Forcing](Recovery/Forcing.lean) |
| Bound the whole description | At most one remaining component exceeds half the parent size. When a single component remains large, the total outside it determines how many levels the smaller components save. | [Budget](Recovery/Budget.lean) · [Description](Recovery/Description.lean) |
| Decode without $M$ | Prove soundness, recovery, existence of a decoder, and both directions of the decision theorem. | [Domain](Recovery/Domain.lean) · [Choices](Recovery/Choices.lean) · [Decoder](Recovery/Decoder.lean) · [Theorem](Recovery/Theorem.lean) |

### Why two pins per unit suffice

The bound is due to [El Maalouly, Haslebacher, Taubner and Wulf, Theorem 9](https://arxiv.org/pdf/2506.22619#page=8). The proof here keeps an integer numerator and a common denominator throughout.

Suppose every pair of edges of $M$ occurs together in some optimum. Repetitions are allowed in a pair. Add one such optimum per pair, retaining multiplicities. Every odd cut has at least one crossing per summand. If $M$ crosses the cut more than once, the summand witnessing two crossing edges supplies strict slack. Multiply the sum by $n+1$ and subtract one copy of $M$. No edge multiplicity becomes negative. Every odd cut still has size at least the new common degree. Any previously fixed edges are respected throughout.

The checked [weighted rounding inequality](Recovery/Rounding.lean) says that the cost of this multigraph is at least its common degree times the minimum cost of a supported perfect matching. This is impossible if $M$ costs more than the optimum. Thus there is a pair of edges that excludes all optima. Fixing that pair raises the integer optimum by at least one. Repeat.

The rounding proof uses a supported perfect matching obtained by the [barrier argument](Recovery/Support.lean). It subtracts a largest feasible multiple after [clearing denominators](Recovery/Peel.lean). Either the residual degree is zero, the support shrinks, or a nontrivial odd cut is tight. In the last case [contract](Recovery/Contract.lean) each side in turn. Charge each departure vertex its minimum internal completion cost, capped at the desired lower bound. [Shore](Recovery/Shore.lean) and [Glue](Recovery/Glue.lean) combine the two estimates. This proves the needed inequality directly, with no imported polyhedral theorem.

## 4. Exact limits

The proof covers the abstract search on simple graphs. It is a noncomputable mathematical specification in Lean. A solver for a listed piece is represented by its exact set of attainable local scores. The formal proof does not analyze the cost of computing that set. The Gallai–Edmonds recognition procedure, the binary assignment reduction for those pieces, parallel-edge handling, the Python implementation, and the claimed asymptotic running time are covered by separate arguments or tests. The stronger bipartite bound in [the residue argument](residue-window.md) is also separate.

In particular, the quantified family of pieces cannot be used to infer an efficient algorithm by declaring every graph easy. The paper uses only the small and slot pieces and charges for solving them. The remaining cost is dominated by guessing the pinned edges.

## 5. Reproduction

Use Lean 4.37.0 on the path and run from `research/`. Only Lean's `Init` and local proof modules are imported.

~~~sh
python3 -B verify_recovery.py
python3 -B verify_recovery.py --full
~~~

The [driver](verify_recovery.py) builds the clique, separator and recovery modules in a fresh temporary directory, treats warnings as errors, and audits the axiom reports. The second command additionally requires `leanchecker`, `leanchecker-paranoid`, `leanexport`, `lean4lean` and `nanoda_bin`. Our internal rebuild and four replay checks passed. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. Proof replay checks the formal statements. Their correspondence to the question and the separate complexity argument still warrant independent review.
