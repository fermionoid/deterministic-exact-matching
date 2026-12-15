# Reproducible finite checks

**Scope.** These are internal checks of the linked proposals, with the target repository at [c7d1e2e](https://github.com/fermionoid/deterministic-exact-matching/tree/c7d1e2e7f23a1e1a047b08f6b3491aee748b83ce). We read the repository notes before assembling this comparison. The scripts do not call the repository solver or its SAT encoding. The pin enumerator was written for this comparison. The other scripts adapt our prior checks, with the public numbering comparison added in [check_relations.py](check_relations.py). Their reruns are reproductions.

## Reproduce from the repository root

Use CPython 3.11 with assertions enabled. The observed version was 3.11.15. All inputs are generated in memory. Only the Python standard library and [odd_cycles.py](odd_cycles.py) are used.

```sh
python3.11 -B research/matching-notes/check_pins.py
python3.11 -B research/matching-notes/check_algebra.py
python3.11 -B research/matching-notes/check_deletions.py
python3.11 -B research/matching-notes/check_odd_cycles.py
python3.11 -B research/matching-notes/check_relations.py
```

## 1. Small pin certificates

[check_pins.py](check_pins.py) enumerates perfect matchings by removing the least remaining vertex with each possible mate, retaining parallel edge IDs. For each prime $q$ and reference matching $M$ in a graph with a missing residue it finds the first subset of $M$ (by size then edge order) that excludes every differently weighted matching. It compares this with the first subset hitting every nonzero single-cycle flip. The two tests share the matching enumeration. Connectivity of the symmetric difference detects one flip.

Write $(a,b)$ for the **minimum and maximum**, over references, of the least pin count. Empty and full-residue cases are counted separately. The first row tries each edge absent or assigned one of the three residues. The second row fixes labels zero on $01,02,03,04,05,12$ in $K_6$. The shifts $w_{ij}\mapsto w_{ij}-p_i-p_j$ add one common offset to the matching sums, and those six equations determine a unique shift since 2 is invertible modulo 3. This represents every labeling of the complete graph up to these shifts.

| Input, $q=3$ | Total | No perfect matching | Full | $(0,0)$ | $(1,1)$ | $(1,2)$ | $(2,2)$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| All labeled simple graphs on four vertices | 4,096 | 343 | 162 | 1,971 | 1,620 | 0 | 0 |
| Normalized complete six-vertex graphs | 19,683 | 0 | 19,482 | 1 | 150 | 20 | 30 |

A small test separates the quantifiers in [EM-17](../../tasks/EM-17.md). On $K_6$ label just the three edges of the triangle on $3,4,5$ by one. Matching sums are zero or one. Pinning $01$ forces a triangle edge. In the reference $03,14,25$, every single pin still permits both sums, while two pins suffice. This is a $(1,2)$ instance. It leaves the proposed upper bound of two open.

The program also checks the [repository's one-pin obstruction](../two-pins.md) on $K_{3,3}$ and $q-2$ disjoint vertex pairs, each having two parallel edges with weights 0 and 1, for $q=3,5,7$. The required pin counts in the latter examples are 1, 3 and 5. No twelve-vertex SAT claim is made.

## 2. An erroneous path replacement and a sign check

[check_algebra.py](check_algebra.py) reproduces the [eight-vertex obstruction](algebra-review.md) with nine physical perfect matchings and six simple alternating terminal paths. The unique edge with projected dependence is $(1,6)$. For the signed edge identity it uses seed 302, characteristics $3,5,7,19$, cycle lengths $2,4,6,8$ and extra-edge multipliers $0,1,2$. Each cell accepts 20 nonsingular draws with a cap of 1,000 attempts. A dual-number Pfaffian recursion gives the derivative independently of the inverse-matrix sum. All 960 comparisons agreed, including 320 with extra-edge multiplier zero. The test constructs trace-zero boundary data. It does not derive the global exceptional-set bound.

## 3. Deletion and reopening

[check_deletions.py](check_deletions.py) enumerates parent completions directly and compares local transfers for odd blocks. Besides a dedicated five-vertex block with a chord, it uses two or three blocks, first block size 3, 5 or 7 and remaining blocks singletons, with and without a return link. Deletion budgets are 2 and 4 in the family. The five branch counts are 15,409 self, 4,622 other, 30,230 free, 20,916 reassigned and 26,940 two-port cases, totaling 98,117.

In two branches the output of the free-port transfer strictly contained a nonempty prescribed-port output. The latter was either $\{17\}$ or $\{18\}$, while the former gave $\{17,18\}$. The distinction matters when turning a proxy into a physical completion.

The second part compares 48,385 queries across two-vertex separators with internal shore sizes $(2,2),(2,4),(4,2)$. It also checks 512 edge prohibition masks for reopening two endpoints in an eight-vertex multigraph modulo five. The Petersen example has matching costs $0,2,2,2,2,2$ and half-difference pairing five. This illustrates the parity issue in the [optional integer lift](prime-algorithm.md). These local tests do not implement the entire algorithm.

## 4. Witness maps and repeated constructions

* [check_odd_cycles.py](check_odd_cycles.py), seed 194754022, compares 686 graphs and 2,080 targets at the **core** stage. It completes both cycles for 57 targets and round-trips 44 witnesses. The largest constructed order is 129,529. The [reduction note](odd-cycles.md) separates core tests, closure checks and full conversions.
* [check_relations.py](check_relations.py) maps the matching indices to $5,4,6,7,3,2,1,0$ and enumerates 52 graphs, 1,560 perfect matchings and 6,734 two-vertex deletion queries for the [four families](relations.md). The runs are deterministic.

None of these counts measures running time on asymptotically large instances. See the [supplement verification record](archive/verification.md) for 21 additional reruns and the [algorithm guide](algorithm-guide.md) for implementation coverage. The tests include blue treewidth components and the porosity solver. The general prime bound is a proof proposal, and the rank-width and budget checks cover individual steps.
