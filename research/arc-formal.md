# What the Lean proof says about rounding negative-cycle covers

[Paper, Sections 4, 5 and 9](output/pdf/negative-cycles.pdf) · [Mathematical argument](arc-cover.md) · [Full replay](lean-audit.md) · [Prior work](cycle-prior-art.md)

These files establish an upper bound for the **arc** version of the covering problem. A negative cycle has strictly negative total integer weight. For an ordered endpoint pair there may be several physical arcs. Each deleted arc costs one. The original Exact Matching problem and the vertex-deletion bound are outside this proof.

## Reading the theorem

See [CycleArc.lean](CycleArc.lean) for **CycleCore.Net.arcRounding**. A network has a vertex type and a physical arc type with source, destination, signed cost and integer mass numerator maps. The inputs include the following data.

* A list of $n$ vertices containing every arc endpoint and a list containing every physical arc. Costs are integers at most one. There is no lower bound on costs. The multiplicity hypothesis counts positions in the list with each ordered endpoint pair. Use complete lists without repetitions for the usual finite graph.
* A positive integer $Q$ and nonnegative integer numerators $p_e$ defining $x_e=p_e/Q$. For every negative simple cycle, the sum of the numerators must be at least $Q$. A circuit is simple when it is nonempty and contains no proper nonempty closed segment. The proof derives the same bound for all negative closed walks by splitting off such segments.
* A positive integer radius $r$ and a nonnegative integer multiplicity bound $\mu$. The input contains no partition, return paths, potential or proposed deletion set.

The conclusion gives integer labels on the vertices. Delete each physical arc $uv$ violating $\ell_v\le\ell_u+w_{uv}$. If $t$ is the number of violated entries and $P=\sum_e p_e$, the theorem states

$$
r^2Qt\le r^2(4r+1)P+2\mu Q n^2.
$$

The conclusion also says explicitly that every negative closed walk uses a deleted arc. In particular the bound is constructive mathematically by the separate paper algorithm. The Lean proof uses existence arguments. It does not extract an efficient program.

[CycleBound.lean](CycleBound.lean) contains **CycleCore.Net.arcCube**. With positive mass and $p_e\le Q$, it chooses a radius and proves

$$
t^3Q^2\le 2744\,\mu n^2P^2.
$$

Here $2744=14^3$. This yields $t\le14\mu^{1/3}(nX)^{2/3}$ at $X=P/Q$. Fractional coordinates may be capped at one for the LP. If the optimum is zero there is no negative cycle. The usual passage to a rational optimum of the finite rational LP, and the interpretation using real cube roots, are external elementary steps.

## Proof structure

| File | Main step |
| --- | --- |
| [CycleCore.lean](CycleCore.lean) | A last-maximum rotation, first threshold crossing and bounded return preclude a negative adjusted walk. Integer minima give a feasible potential. A sum over all common offsets bounds the number of violations for one labeling. |
| [CycleLayer.lean](CycleLayer.lean) | The size of a directed boundary is bounded using endpoint multiplicities and adjacent layers. An integer growth inequality replaces the real square roots. A distant ordered pair supplies disjoint forward and backward balls even when there is no path at all. |
| [CycleArc.lean](CycleArc.lean) | Recursive separation strictly decreases both vertex counts. Raising all labels on one side protects the incoming direction. The outgoing direction is charged to the square-size drop. Heavy arcs are paid from their own numerators. |
| [CycleBound.lean](CycleBound.lean) | The least radius with $r^3P\ge\mu n^2 Q$ satisfies $r^3P\le8\mu n^2Q$ and $Qt\le7rP$. Cubing and cancelling a positive factor gives the displayed result. |

## Reproduction and limits

Run from the research directory with Lean 4.37.0 and Python 3.11 or newer.

~~~sh
python3 -B verify_all_lean.py CycleBound
~~~

The four modules use only the core library. The test runner treats warnings as errors and audits all 33 requested declarations, including both final statements. The [snapshot](lean-audit.md) identifies the exact source files. No local machine paths are needed. No formal verification of the Python implementation, polynomial running time, vertex bound, lower examples, firstness or independent peer review follows from this replay.
