# Research notes and reproduction guide · 研究笔记与复现

[English](#english) · [中文](#中文) · [Problem / 原题](../README.md)

## English

> **Research drafts awaiting independent review**
>
> These notes document a collaborative experiment with AI agents on [Problem 1 from Chao Xu (许超)](https://chaoxu.prof/pages/open-problems.html). The general problem remains open. The drafts have not been peer reviewed. No priority claim is made.

[Problem and small-instance oracle](../README.md) · [Contributors and sources](../reviews/README.md) · [@NickGuAI’s proposal on the three-gain case](https://github.com/fermionoid/deterministic-exact-matching/pull/1)

### Recent drafts on the integer and modular questions

* [From Exact Matching to strictly Δ-modular IP](strict-delta/README.md) proposes a deterministic feasibility algorithm for every fixed Δ using bounded directed-cycle deletion. The transfer and a repair to the wall argument await independent review. [Proof](strict-delta/tu-feasibility.md) · [PDF](strict-delta/transfer.pdf) · [Checks](strict-delta/verification.md) · [Issue #3](https://github.com/fermionoid/deterministic-exact-matching/issues/3)

* [Testing without the underlying graph](bundle/hidden.md) handles exponentially many physical exchanges if the smaller representation has polynomially many exchange directions. A [cross-check](bundle/hidden-checks.json) compares the raw graph with a separate sum over the hidden choices.

* [An equal split that leaves only one matching](bundle/halves.md) reduces arbitrary Exact Matching to finding two equal groups. After crossing edges are deleted, a planted split can be checked by leaf removal. [Signed split sizes](bundle/partitions.md) · [Lean scope](lean-audit.md)
* [A table using one prime per vertex](bundle/blind.md) works without the layout in the fourteen examples below. A [rank threshold](bundle/rank-table.md) holds for a second family. The table changes all entries.

* [Identical local Pfaffian data can hide opposite answers](bundle/serial.md). A [single table](bundle/transfer.md) works on all fourteen example colourings. The [uniform template](bundle/template.md) encodes arbitrary inputs under the same observation restriction. The [determinant variant](bundle/adjacent.md) has only the two adjacent coefficients visible.

* [Full rank can hide any exact target](bundle/fullrank.md). The [fixed-order counterexample](bundle/order-trap.md) defeats a specific family of assignments. An [algorithm for minimum matrix edits](bundle/minrepair.md) recovers every target in one example, with no such guarantee in general.

* [Testing an exact layer after cancellation](bundle/response.md) permits factorially many primitive trades under a factorization hypothesis. A [192-vertex witness](bundle/response-192.json) and a [reverse reduction](bundle/response-lift.md) illustrate the scope. The general problem remains open.

* [An alphabet threshold for universal Pfaffian tests](bundle/palette.md) gives matching orders for the number of distinct edge weights per assignment. The general upper bound is nonuniform. An [explicit construction](bundle/explicit.md) needs a bound on primitive trades. [Code](bundle/palette.py) · [Local Lean proof](Palette.lean)
* [Six-cycle exchanges](bundle/conflicts.md) reduce the measured sign rank from 114 to zero on a 256-vertex graph. A separate [cubic construction](bundle/trade-barrier.md) limits local improvement and all-solution cover methods. [Lean replay and scope](lean-audit.md) lists the exact statements checked.
* [Correcting the sign only at minimum price](bundle/leading.md) gives a [solver](bundle/leading.py) with no exceptional edge budget. It is polynomial for logarithmic residual rank and polynomially bounded prices. The [96-vertex example](bundle/leading.md#5-an-unbounded-separation-from-correcting-all-signs) separates the two sign tests. The [Lean proofs](Leading.lean) cover selected implications.
* [Combining choices of exceptional edges](bundle/README.md) handles a two-colour background of bounded treewidth and a limited number of selected extra edges. The proposed algorithm retains the exact integer target. The [checks](bundle/checks.py) test local steps only. A separate [working solver](bundle/signed.py) uses a binary sign correction and returns [integer-target witnesses](bundle/runs.md).
* [Fixed-prime proof reconstruction](prime-pinning/README.md) · [Manuscript](prime-pinning/prime-pinning.pdf) · [PR #2](https://github.com/fermionoid/deterministic-exact-matching/pull/2). The proposed polynomial bound depends on the prime. The review of Lemma 9 covers one step.

### A linear vertex kernel

[Paper](output/pdf/degree-gap.pdf) · [TeX](degree-gap.tex) · [Online proof](degree-gap.md) · [Kernel](degree_kernel.py) · [Reverse map](linear_padding.py) · [Lean lemmas](Kernel.lean)

The graph has $O(c+1)$ vertices after reduction, where $c$ is the degree-sum defect. We can lift witnesses to the input. One square example passes through a 268-vertex graph and then a 40-vertex core. See the [graph checks](verify_kernel.py), [reverse checks](verify_linear.py) and [Lean driver](verify_kernel_lean.py). Run these commands from this directory. The last needs Lean 4.37.0. See [verification scope](degree-gap.md#10-reproduction-and-scope) before using `--full`.

```sh
python3 -B degree_kernel.py ../cases/square.json --solve
python3 -B verify_kernel.py
python3 -B verify_linear.py
python3 -B verify_kernel_lean.py
```

### Short repairs and degree sums

[Paper](output/pdf/robust.pdf) · [TeX](robust.tex) · [Online argument](robust.md) · [Search](robust_search.py) · [Tests](verify_robust.py)

A bounded degree-sum defect gives a polynomial-time algorithm in general graphs and a corresponding result on balanced bipartite graphs. [The Lean proof](Robust/Theorem.lean) checks the search equivalence under the stated interpolation rules. [Rebuild and replay](verify_density.py) · [Scope and limits](robust.md#11-what-lean-checks).

The [padding construction](degree_padding.py) shows that allowing any fixed positive power of the order as a deficit from half the order would suffice for unrestricted Exact Matching. [Independent enumeration checks](verify_padding.py) compare the whole even spectrum and verify that all edges are allowed. Sections 8 and 9 of the online argument treat random graphs and a promise on vertex deletions.

### The general decision problem

[What the solver proves](decision.md) · [Solver](decision.py) · [Examples](decision_cases.py) · [Tests](test_decision.py) · [Checks](verify_decision.py)

[Negative certificates](learned-cuts.md) · [Verifier](learned_cuts.py) · [Shared resources](agreement.md) · [Limits of projected counts](joint-counts.md)

The polynomial probe can stop with `unknown`. The full decision procedure may need exponential search. [Section 9](decision.md#9-reproduction) gives the verification ranges and distinguishes full graph decisions from checks of individual filters.

[Two vacant vertices](vacancies.md) · [Search](vacancies.py) · [Checks](verify_vacancies.py). Even retaining all fixed-degree edge products as a linear basis can lose the sole witness in this search. On a 110-vertex example the degree-zero search misses only the solution with seven red edges.

### Negative cycles and the cost of preserving an assignment

[Joint paper](output/pdf/negative-cycles.pdf) · [Lean upper bound and lower examples](arc-formal.md) · [TeX](negative-cycles.tex) · [Prior work](cycle-prior-art.md) · [Search record](cycle-search.json)

The same family of boards exhibits both sharp integrality gaps. [Deleting alternatives](arc-cover.md) gives order $n^{2/3}$ on simple boards. The [stage formulas](stage-covers.md) compute both optima for both operations. [Arc algorithm](arc_cover.py) · [Formulas](stage_covers.py) · [Stage checks](stage-cover-checks.json)

[The cost of stopping all improvements](negative-cover.md) · [Directed rounding](median_cover.py) · [Reproduction](negative-cover-checks.json)

For bipartite matchings the natural fractional cover of cost-decreasing cycles can underestimate the number of required pins by a factor of order $\sqrt n$. A matching upper bound follows by comparing medians of cumulative costs. The [general-graph algorithm](general-cover.md) has a logarithmic loss and needs no fractional oracle. [Code](general_cover.py) · [Checks](general-cover-checks.json) This concerns making one specified matching optimal.

### A proposed subexponential algorithm

[Paper](output/pdf/general-search.pdf) · [TeX](general-search.tex) · [General graphs](general-search.md) · [Long augmentations](augment-separator.md) · [Bipartite graphs](short-cycles.md)

The general argument bounds the number of matching edges that have to be guessed to recover one witness per attainable count. A long shortest augmenting path leads to a partition whose odd parts nearly use up their neighbors. The remaining search is still superpolynomial.

[General search](general_search.py) · [Checks](verify_general.py) · [Path comparisons](verify_augment.py) · [Bipartite search](short_cycles.py) · [Bipartite checks](verify_short_cycles.py)

[Sharper bipartite bound](residue-window.md) · [Pin count and arithmetic](residue_window.py) · [Checks](verify_window.py). Two sets of disjoint alternating cycles give a stronger bipartite bound of $2^{O(n^{2/3}\log^{5/3}(2n)(1+\log\log(2n))^{2/3})}$ on $n$ rows. One set supplies an interval of multiples and the other corrects the residue. See Sections 15–17 of the paper.

[Abstract search in Lean](Recovery/Theorem.lean) · [What it proves](recovery.md) · [Rebuild](verify_recovery.py). The formal proof covers the number of pins, all choices allowed by the decoder, and both directions of the decision theorem for simple graphs. Exact local lists are specified as mathematical sets. The running time is analyzed separately.

[Fixed-order limitation](order-boundary.md) · [Construction](order_boundary.py) · [Checks](verify_boundary.py). A single priority order in the bipartite search can require $\Omega(\sqrt n)$ pins for one of two specified targets.

[Lean proof of the adaptive separator](Separator/Adaptive.lean) · [How the radius is saved](augment-separator.md#8-charging-each-size-scale-across-all-restarts) · [Uniform version](Separator/Theorem.lean) · [Checker](verify_separator.py) · [Scope](augment-separator.md#7-exactly-what-lean-checks). The [clique inequality](CliqueCompletion.lean) is one step in the verified statement from Section 8.1, which uses matching costs directly.

### Algorithms and special cases

| Notes | Claim and scope | How to check |
| --- | --- | --- |
| [Counting red blocks and endpoints](counts/README.md) · [Proof](counts/theory.md) · [Papers](counts/routes.md) | A proposed algorithm parameterized by the dimension after signed balances. The [EM-04](../tasks/EM-04.md) family tests recombination of pinned extrema. | [Line search](counts/block_counts.py) · [Counterexamples](counts/stress.md) · [Checks](counts/verify_solver.py) |
| [Fixed finite abelian groups](fixed-group.md) · [English PDF](output/pdf/fixed-group.pdf) · [TeX](fixed-group.tex) | Proposed deterministic algorithm for all attainable sums and witnesses in bipartite graphs. The exponent can depend on the group. Check [terminals](../tasks/EM-09.md), [wall closure](../tasks/EM-10.md) or [adaptive search](../tasks/EM-11.md). | [Code](fixed_group.py) · [Tests](test_fixed_group.py) · [Matching](verify_groups.py) · [Minors](verify_transfer.py) · [Wall](verify_wall.py) |
| [Red endpoint counts](profiles.md) · [English PDF](output/pdf/profiles.pdf) · [TeX](profiles.tex) | Following [NickGuAI’s proposal](https://github.com/fermionoid/deterministic-exact-matching/pull/1), recover the full affine hull and use its target-slice dimension as the parameter. | [Solver](profiles.py) · [Integer search](integer_sections.py) · [Tests](test_profiles.py) · [Checks](verify_profiles.py) · [Figures](draw_profiles.py) |
| [Few distinct totals](span.md) · [English PDF](output/pdf/span.pdf) · [TeX](span.tex) | Proposed fixed-parameter algorithms for bipartite graphs by the span or number of attainable weights. The target alone may be small while both parameters grow. | [Solver](span_matching.py) · [Flow](span_flow.py) · [Compression](few_totals.py) · [Tests](test_span.py) · [Checks](verify_span.py) · [Figures](draw_span.py) |
| [Matching at the deficiency bound](gammoid.md) · [PDF](output/pdf/gammoid.pdf) · [TeX](gammoid.tex) | In a general graph with base and special edges, list all red counts when the base edges form a maximum matching of the base graph. The parameter is the number of special edges then needed. Includes a proposed representative-family theorem for tuples in one gammoid. | [Linkages](gammoid.py) · [Matching](tight_matching.py) · [Tests](test_gammoid.py) · [Checks](verify_gammoid.py) · [Figures](draw_gammoid.py) |
| [Small linkages and odd blocks](cut-covers.md) · [PDF](output/pdf/cut-covers.pdf) · [TeX](cut-covers.tex) | Single-terminal cuts give a product cover for linkable tuples. This yields algorithms for Birkhoff–von Neumann graphs by span or number of totals, and for a stable set joined to odd factor-critical blocks with restricted weights by the surplus over one attachment per block. | [Cuts](cut_profiles.py) · [Double cover](fractional_span.py) · [Odd blocks](odd_blocks.py) · [Tests](test_cut_covers.py) · [Checks](verify_cut_covers.py) · [Figures](draw_cut_covers.py) |
| [Bounded changes](bounded-change.md) | Two proofs using search near the extremes when every single alternating-cycle flip has bounded change. | [Code](cycle_step.py) · [Tests](test_cycle_step.py) |
| [Additive relations](additive-blocks.md) | In general graphs, the extreme matchings suffice if nonzero absolute changes obey no relation $a+b=c$. The set covering the changes is a promise. | [Code](cycle_step.py) |
| [Three gains](hexagon.md) | The projected points fill an integer hexagon. Efficient optimization of its slanted boundaries is open. | [Code](hexagon.py) · [Checks](verify_hexagon.py) · [Tests](test_hexagon.py) |
| [Vector interpolation](vector-projection.md) → [Finitely many changes](finite-types.md) | The vector method fixes the dimension and change bound. The first proof for a fixed number of changes treats bipartite graphs. | [Rank checks and a modified Petersen graph](verify_lift.py) |
| [Six vertices and matching modulo 3](bvn3.md) · [English PDF](output/pdf/bvn3.pdf) · [TeX](bvn3.tex) | A six-vertex deletion bound for Birkhoff–von Neumann graphs and an algorithm for avoiding two group elements. | [Solver](bvn3.py) · [Local tables](verify_ports.py) · [Second implementation](audit_ports.py) · [Small graphs](verify_bvn3.py) · [Tests](test_bvn3.py) |
| [Birkhoff–von Neumann graphs](solid.md) · [English PDF](output/pdf/solid.pdf) · [TeX](solid.tex) | Integer generation of matching relations and an extension of the fixed-change algorithm to Birkhoff–von Neumann graphs. | [Code](solid.py) · [Enumeration](verify_solid.py) · [Smith form](smith_solid.py) · [Tests](test_solid.py) |
| [Vertex deletions](holes.md) · [English PDF](output/pdf/holes.pdf) · [TeX](holes.tex) | General graphs with a constant-weight remainder. The exponent depends on the deletion count. | [Code](holes.py) · [Tests](test_holes.py) · [Checks](verify_holes.py) |

### Determinants and the Birkhoff graph

| Notes | Claim and scope | Code and checks |
| --- | --- | --- |
| [Interior cancellation](interior.md) | A complete twelve-row board with all counts attainable and 1,408 one-red solutions that cancel under a specified weighting. | [Generator](interior.py) · [Coefficients](verify_interior.py) · [Tests](test_interior.py) |
| [Birkhoff graph](birkhoff.md) · [English PDF](output/pdf/birkhoff.pdf) · [TeX](birkhoff.tex) | Proposed proof of the base-two conjecture on independent sets and a [quantitative improvement](birkhoff-quant.md). The [Lean proof](even-cycle.md) covers the even weighted sum. | [Code](birkhoff.py) · [Ribbons](verify_birkhoff.py) · [Series](check_characters.py) · [Tests](test_birkhoff.py) · [Figures](draw_birkhoff.py) |
| [Additive labels](beyond-two.md) · [English PDF](output/pdf/beyond-two.pdf) · [TeX](beyond-two.tex) | A proposed collision bound with base strictly above two, assuming no balanced simple cycle of length divisible by four. | [Code](phase.py) · [Checks](verify_phase.py) · [Tests](test_phase.py) · [Figures](draw_phase.py) |
| [Seven-row construction](affine-family.md) | For every order at least seven and every interior target, find a graph missed by the fixed test. | [Generator](affine_family.py) · [Interpolation](interpolate.py) · [Comparison](verify_interpolation.py) · [Tests](test_interpolate.py) |
| [Determinant weights](affine-slice.md) | A specific weighting cancels all 192 target matchings. The row order matters. | [Integer coefficient check](verify_affine.py) |

### Matching extensions

| Notes | Claim and scope | Code and checks |
| --- | --- | --- |
| [Hitting walks](walks.md) · [English PDF](output/pdf/walks.pdf) · [TeX](walks.tex) | A fifth-degree flow threshold, a common rank bound and a separator for finite groups. | [Base changes](ascent.py) · [Groups](group_walk.py) · [Tests](test_walks.py) · [Checks](verify_walks.py) |
| [Matching extensions](layered.md) · [English PDF](output/pdf/layered.pdf) · [TeX](layered.tex) | A sufficient condition using flow in cost layers, and a rank obstruction. | [Layers](layered.py) · [Ranks](transfer_cost.py) · [Tests](test_layered.py) · [Flow check](verify_layered.py) · [Coefficient check](verify_cost_rank.py) |
| [Skew corners](skew.md) · [English PDF](output/pdf/skew.pdf) · [TeX](skew.tex) | A near-quadratic rank lower bound on negative instances, even for simple graphs of maximum degree three. | [Construction](skew.py) · [Tests](test_skew.py) · [Counts and ranks](verify_skew.py) |
| [Small increments](spread.md) · [English PDF](output/pdf/spread.pdf) | Deterministic path selection and rerouting. A nonempty hitting set may leave feasibility undecided. | [Code](spread.py) · [Deterministic selection](reroute.py) · [Tests](test_spread.py) · [Checks](verify_spread.py) |

### Modular constraints

**Related preprint.** [Minimum-cost perfect matchings with forbidden sums](https://arxiv.org/abs/2612.39145) ([PDF](https://arxiv.org/pdf/2612.39145)) treats general graphs and arbitrary abelian groups. For a fixed number of forbidden sums, it gives a deterministic polynomial-time algorithm for minimum-cost perfect matching. The [small-support notes](small-support.md) cover an earlier bipartite case.

| Notes | Claim and scope | Code and checks |
| --- | --- | --- |
| [Modulo 3](mod3.md) · [English PDF](output/pdf/mod3.pdf) | Decision and construction in bipartite graphs, extended to avoiding two group elements. Exact equality is stronger than congruence. | [Code](mod3.py) · [Small graph check](verify_mod3.py) |
| [Modulo 4](mod4.md) · [English PDF](output/pdf/mod4.pdf) · [TeX](mod4.tex) | Bipartite graphs over the cyclic group of order four. The running-time constants are very large. | [Code](mod4.py) · [Finite checks](verify_four.py) |
| [Two parity constraints](klein.md) · [English PDF](output/pdf/klein.pdf) · [TeX](klein.tex) | The Klein four-group. With the cyclic case this would imply deterministic feasibility for strictly 4-modular integer programs. | [Code](klein.py) · [Checks](verify_klein.py) |
| [Two pins modulo 3](two-pins.md) | A question for general graphs, with a hand proof through ten vertices and a SAT check at twelve. | [Five pairs](verify_pins.py) · [CNF](pins_cnf.py) · [Tests](test_pins.py) |
| [Small sets of forbidden sums](small-support.md) | Integer and modular coordinates with a fixed number of forbidden sums. The moduli may grow. | [Code](small_support.py) · [Tests](test_small_support.py) · [Example](verify_support.py) |
| [Forbidden sets](forbidden.md) → [Sidon sets](sidon.md) | Special forbidden sets and reductions to small groups. The cyclic solver uses the fixed-group algorithm on reduced instances. Set `fallback=False` to inspect a residual case. | [Decision and construction](forbidden.py) · [Helpers](sidon.py) |
| [Thin edges](thin.md) → [Modulo 5](five.md) | Avoiding three specified values modulo 5. The classification proof uses a finite computation. | [Classification check](verify_five.py) · [Tests](test_five.py) |

### Edge colorings

| Notes | Claim and scope | Code and checks |
| --- | --- | --- |
| [Two matching decompositions](unbounded.md) · [English PDF](output/pdf/unbounded.pdf) | Edge-coloring reconfiguration and matching toric ideals. Section 4 explains the limitation on one encoding strategy. | [Checks](verify_toric.py) · [5-regular example](degree-five.csv) |

### Run the tests

Start at the repository root with Python 3.10 or newer. The following commands use only the standard library. Keep Python assertions enabled.

```sh
python3 -m unittest -v test_oracle
cd research
python3 -m unittest -v test_mod3 test_mod4 test_klein test_forbidden test_sidon test_five test_fixed_group test_small_support
python3 -m unittest -v test_interior test_birkhoff test_phase test_span
python3 verify_span.py
python3 verify_interior.py
python3 verify_birkhoff.py
python3 check_characters.py
python3 verify_phase.py
python3 verify_affine.py
python3 -m unittest -v test_interpolate
python3 verify_interpolation.py
python3 verify_toric.py
python3 verify_lift.py
python3 verify_five.py
python3 verify_mod3.py
python3 verify_four.py
python3 verify_klein.py
python3 verify_groups.py
python3 verify_transfer.py
python3 verify_wall.py
python3 verify_support.py
python3 -m unittest -v test_pins
python3 verify_pins.py
python3 -m unittest -v test_solid
python3 verify_solid.py
python3 -m unittest -v test_bvn3
python3 verify_ports.py
python3 audit_ports.py
python3 verify_bvn3.py
```

The fixed-group solver enumerates group elements. The examples in [the implementation notes](fixed-group.md) use small orders.

Expected checks include the following.

- `verify_groups.py` compares 10,883 two-row inputs and 168 larger samples with enumeration. `verify_transfer.py` checks 83,340 determinant identities. `verify_wall.py` tests 510 boundary choices and 2,560 winding adjustments.

- `verify_support.py` compares 1,532 choices of blocked sets on two independent switches and illustrates why pair relations alone can fail.
- `verify_interpolation.py` compares every coefficient on seven, eight and eleven rows before and after a swap. Add `--grid` to test both families on 150 inputs.
- `verify_affine.py` finds 192 matchings, 96 of each sign. All 56 integer coefficients vanish.
- `verify_toric.py` checks constructions for $3\le d\le12$. The argument for arbitrary $d$ is in the note.
- `verify_ports.py` and `audit_ports.py` check the same five local claims with different enumerations. Both are internal. `verify_bvn3.py` checks relative weight vectors and larger signed examples.
- `verify_solid.py` checks 4,649 BvN graphs with perfect matchings on eight vertices. With SymPy installed, run `python3 smith_solid.py` for a second implementation on the same graph list.
- `verify_lift.py` covers 65,536 subgraphs of $K_{4,4}$ and 32,768 subgraphs of $K_6$, plus a 12-vertex counterexample.
- `verify_five.py` checks 50,847 candidate extensions. See the [classification table](five.md).
- `verify_mod3.py` reports one exception with three vertices per side and none with four or five, using symmetry to group equivalent cases.
- `verify_four.py` checks 15,625 three-row inputs with a fixed zero diagonal, 36 orders of first and last contacts, and six separator patterns. It cannot test the large-instance cutoff.
- `verify_klein.py` checks 729 link sets, 256 offset choices, 15,625 three-row inputs and 195,632 valid deletion boundaries.

The general graph tests and the small-increment tests also use NetworkX. Run these commands from `research/`, preferably in a virtual environment.

```sh
python3 -m pip install 'networkx>=3,<4'
python3 -m unittest -v test_cycle_step test_hexagon test_spread test_holes test_layered test_skew test_walks test_profiles test_gammoid test_cut_covers test_decision
python3 verify_decision.py
python3 profiles.py
python3 verify_profiles.py --extended
python3 verify_gammoid.py
python3 verify_cut_covers.py
python3 verify_hexagon.py
python3 verify_spread.py
python3 verify_layered.py
python3 verify_cost_rank.py
python3 verify_skew.py
python3 verify_walks.py
python3 verify_holes.py
```

The fallback algorithms can be exponential. In particular, `cycle_step.exact` may use exponential search without the promise on changes, and `fallback=True` permits exponential search in the forbidden-set solver. Small-instance checks alone cannot prove general claims.

### Replay the Lean modules

Run `python3 -B verify_all_lean.py` in this directory with Lean 4.37.0 on PATH. The [audit](lean-audit.md) describes 93 source files and 223 axiom reports, including the local exchange, four-port and alphabet proofs. Compilation covers the formal statements and their explicit hypotheses.

### Check the finite certificate in Lean

[Scope and proof](even-cycle.md) · [Source](EvenCycle.lean) · [Runner](verify_lean.py)

The optional Lean 4.37.0 check covers the even weighted sum in the Birkhoff graph draft. The graph and character arguments still need review. The full replay requires the checker binaries listed in the guide.

```sh
python3 -B verify_lean.py
python3 -B verify_lean.py --full
```

### Rebuild the English PDFs

The tables above link each PDF to its topic. With ReportLab and Tectonic available, run these commands from the research directory.

```sh
python3 -m pip install reportlab
python3 draw_figures.py
python3 draw_detour.py
python3 draw_four.py
python3 draw_klein.py
python3 draw_group.py
python3 draw_spread.py
python3 draw_layered.py
python3 draw_skew.py
python3 draw_birkhoff.py
python3 draw_phase.py
python3 draw_profiles.py
python3 draw_span.py
python3 draw_gammoid.py
python3 draw_cut_covers.py
python3 draw_cycle_covers.py
python3 draw_holes.py
python3 draw_bvn3.py
tectonic --outdir output/pdf bvn3.tex
python3 draw_solid.py
tectonic --outdir output/pdf solid.tex
tectonic --outdir output/pdf holes.tex
tectonic --outdir output/pdf spread.tex
tectonic --outdir output/pdf layered.tex
tectonic --outdir output/pdf skew.tex
tectonic --outdir output/pdf walks.tex
tectonic --outdir output/pdf birkhoff.tex
tectonic --outdir output/pdf beyond-two.tex
tectonic --outdir output/pdf profiles.tex
tectonic --outdir output/pdf span.tex
tectonic --outdir output/pdf gammoid.tex
tectonic --outdir output/pdf cut-covers.tex
tectonic --outdir output/pdf negative-cycles.tex
tectonic --outdir output/pdf fixed-group.tex
tectonic --outdir output/pdf mod3.tex
tectonic --outdir output/pdf mod4.tex
tectonic --outdir output/pdf klein.tex
tectonic --outdir output/pdf unbounded.tex
```

---

## 中文

> **研究草稿 · 待独立复核**
>
> 这里记录大家和各自的 AI 助手共同推进的数学研究，选题来自[许超（Chao Xu）的 Open Problems 第 1 题](https://chaoxu.prof/pages/open-problems.html)。这些材料由 AI 辅助整理，未经过同行评审，也未完成优先权核查。一般图上的原问题仍然开放。

[题目与小图验证器](../README.md#中文) · [贡献者与来源](../reviews/README.md#中文) · [@NickGuAI 关于三种改变量的提案](https://github.com/fermionoid/deterministic-exact-matching/pull/1)

### 精确整数目标与模素数问题的新稿

* [从精确匹配到严格 Δ 模整数规划](strict-delta/README.md)提出一条利用有向环删点定理处理任意固定 Δ 可行性的路线。归约和墙内接路的修补均待独立复核。[证明](strict-delta/tu-feasibility.md) · [PDF](strict-delta/transfer.pdf) · [核查](strict-delta/verification.md) · [Issue #3](https://github.com/fermionoid/deterministic-exact-matching/issues/3)

* [看不到底层小图时怎样选权重](bundle/hidden.md)。只要求小图的换边方向有多项式种，展开后的图可以有指数种。另有[两种计算的对照记录](bundle/hidden-checks.json)。

* [等分后只剩一个完美匹配](bundle/halves.md)。任意原题都能归约到寻找两个等大的组。删去跨组边后，构造给出的等分只需反复取出度数为 1 的顶点即可核验。[带符号的划分大小](bundle/partitions.md) · [Lean 核验范围](lean-audit.md)
* [每个顶点一个素数](bundle/blind.md)给出的赋权无需知道下面 14 个例子的构造编号，但会改变所有边权。另一族图有[精确的赋权秩门槛](bundle/rank-table.md)。

* [同样的局部测试，答案相反](bundle/serial.md)。[同一组改动](bundle/transfer.md)能检出示例中 14 种配色的全部可行情况。[统一构造](bundle/template.md)把任意原题编码进这种观测限制中。[相邻项版本](bundle/adjacent.md)只有目标两侧的系数非零。

* [满秩矩阵仍可藏住任意精确目标](bundle/fullrank.md)。[固定顺序的反例](bundle/order-trap.md)排除了一类赋权。[最少改动算法](bundle/minrepair.md)在一个例子中找回了所有可达值，但一般情形仍然开放。

* [相消后的确定性测试](bundle/response.md)在特定分解条件下允许阶乘数量的换边方式。[192 顶点匹配](bundle/response-192.json)展示可行性，[反向归约](bundle/response-lift.md)说明一般问题仍然开放。

* [通用 Pfaffian 测试的权值种数门槛](bundle/palette.md)给出同阶的上下界。一般图上的上界只保证存在一组有效测试。[确定性构造](bundle/explicit.md)还要求不可再拆的换边方式数量有界。[程序](bundle/palette.py) · [Lean 局部证明](Palette.lean)
* [六边形换边](bundle/conflicts.md)在一张 256 顶点图上把算出的秩从 114 降到了 0。另一族[三正则图](bundle/trade-barrier.md)揭示了局部改进和覆盖所有解的局限。[Lean 复核范围](lean-audit.md)列出了已核验的具体命题。
* [只校正最低代价层的符号](bundle/leading.md)给出[无需限制例外边数量的算法](bundle/leading.py)。当剩余秩至多为对数级，且价格大小有多项式上界时，算法在多项式时间内完成。[96 顶点的例子](bundle/leading.md#5-an-unbounded-separation-from-correcting-all-signs)展示了它和原方法的区别。[Lean 证明](Leading.lean)覆盖部分关键推论。
* [合并额外边的选择](bundle/README.md)讨论有界树宽的红蓝底图和少量被选中的额外边，保留精确的红边数目标。[定价检查](bundle/checks.py)只覆盖局部步骤。另有一套[可运行的求解器](bundle/signed.py)，用符号校正恢复[精确目标下的实际匹配](bundle/runs.md)。
* [固定素数证明重构](prime-pinning/README.md) · [完整稿](prime-pinning/prime-pinning.pdf) · [PR #2](https://github.com/fermionoid/deterministic-exact-matching/pull/2)。多项式次数依赖素数，盲审只覆盖引理 9 及其应用。

### 顶点数的线性压缩

[英文论文](output/pdf/degree-gap.pdf) · [TeX](degree-gap.tex) · [在线证明](degree-gap.md) · [压缩程序](degree_kernel.py) · [反向构造](linear_padding.py) · [Lean 引理](Kernel.lean)

压缩后的图有 $O(c+1)$ 个顶点，其中 $c$ 是度数和缺口。小图的解能还原成输入图的匹配。一个四边形例子先扩成 268 个顶点，再压到 40 个顶点。可查阅[图上的核验](verify_kernel.py)、[反向核验](verify_linear.py)和 [Lean 检查程序](verify_kernel_lean.py)。以下命令从本目录运行，最后一条需要 Lean 4.37.0。使用 `--full` 前请看[核验范围](degree-gap.md#10-reproduction-and-scope)。

```sh
python3 -B degree_kernel.py ../cases/square.json --solve
python3 -B verify_kernel.py
python3 -B verify_linear.py
python3 -B verify_kernel_lean.py
```

### 短增广路与度数和

[英文论文](output/pdf/robust.pdf) · [TeX](robust.tex) · [在线证明](robust.md) · [程序](robust_search.py) · [核验](verify_robust.py)

非邻接点度数和的缺口有常数上界时，草稿给出一般图上的多项式算法，平衡二分图也有对应结论。[Lean 证明](Robust/Theorem.lean)核验了按给定插值规则搜索的充要性。[编译与重放](verify_density.py) · [核验范围](robust.md#11-what-lean-checks)。

[加点归约](degree_padding.py)说明，若最小度与顶点数一半的缺口可以达到顶点数的任意固定正幂，就能处理不受限的原题。[独立枚举](verify_padding.py)核对所有偶数目标并确认每条边都属于某个完美匹配。在线证明第 8、9 节分别处理随机图与删点后仍能完美匹配的情形。

### 一般图上的原题

[原理和边界](decision.md) · [判定程序](decision.py) · [算例](decision_cases.py) · [测试](test_decision.py) · [复核](verify_decision.py)

[无解证书](learned-cuts.md) · [验证器](learned_cuts.py) · [共用资源](agreement.md) · [计数投影的局限](joint-counts.md)

多项式时间的检查可能返回 `unknown`，完整判定过程最坏可能需要指数时间。[第 9 节](decision.md#9-reproduction)列出复算范围，并区分整张图的判定和单项判据的核对。

[两个空位的搜索](vacancies.md) · [程序](vacancies.py) · [核验](verify_vacancies.py)。即使保留固定阶以内所有边组合的线性基，这套搜索也可能漏掉唯一解。零阶版本在一张 110 个顶点的图上唯独漏掉了恰好 7 条红边的解。

### 负环和维持给定匹配最优的代价

[英文论文](output/pdf/negative-cycles.pdf) · [删边上界和两族下界的 Lean 证明](arc-formal.md) · [TeX](negative-cycles.tex) · [文献对照](cycle-prior-art.md) · [检索记录](cycle-search.json)

同一族棋盘可以同时达到两种最坏比值。在简单二分图上，[禁用竞争边](arc-cover.md)对应的量级为 $n^{2/3}$。[分层构造](stage-covers.md)给出了两种操作各自的整数与分数最优值。[删边算法](arc_cover.py) · [计算公式](stage_covers.py) · [核验](stage-cover-checks.json)

[挡住所有改进需要固定多少条边](negative-cover.md) · [有向图取整程序](median_cover.py) · [复算记录](negative-cover-checks.json)

在二分图上，覆盖所有降成本交替环的分数解最多能把所需的固定边数低估到相差 $\sqrt n$ 量级。累计费用中位数的论证给出了同阶上界。[一般图算法](general-cover.md)的上界还差对数因子，但不需要先算出分数最优解。[代码](general_cover.py) · [实验记录](general-cover-checks.json)。这个结果只针对把给定匹配变成最优匹配的步骤。

### 候选次指数算法

[英文论文](output/pdf/general-search.pdf) · [TeX](general-search.tex) · [一般图证明](general-search.md) · [长增广路](augment-separator.md) · [二分图证明](short-cycles.md)

在一般图上，证明给出了一个数量上界，说明猜中多少条匹配边就足以恢复每个可达红边数的一组解。最短增广路很长时，可以把图拆开，其中奇数个顶点的部分几乎用尽了可用的外部邻点。剩下的枚举仍然需要超多项式时间。

[一般图程序](general_search.py) · [复核](verify_general.py) · [路径对照](verify_augment.py) · [二分图程序](short_cycles.py) · [二分图核验](verify_short_cycles.py)

[二分图改进](residue-window.md) · [边数上界和算术构造](residue_window.py) · [核验](verify_window.py)。二分图里，一组不交的交替环提供一段连续倍数，另一组负责调整余数。对 $n$ 行的图，候选时间界改进到 $2^{O(n^{2/3}\log^{5/3}(2n)(1+\log\log(2n))^{2/3})}$。见论文第 15 至 17 节。

[抽象搜索的 Lean 证明](Recovery/Theorem.lean) · [核验范围](recovery.md) · [复算](verify_recovery.py)。在简单图上，形式化证明覆盖固定边数的上界、解码器允许的所有选择，以及判定定理的两个方向。局部计数表按精确集合定义，运行时间另行分析。

[固定顺序的局限](order-boundary.md) · [构造](order_boundary.py) · [核验](verify_boundary.py)。二分图算法只用一套优先顺序时，两个指定目标中至少一个可能需要固定 $\Omega(\sqrt n)$ 条边。

[按规模计费的分解引理](Separator/Adaptive.lean) · [缩短半径的证明](augment-separator.md#8-charging-each-size-scale-across-all-restarts) · [统一半径版](Separator/Theorem.lean) · [核验程序](verify_separator.py) · [核验范围](augment-separator.md#7-exactly-what-lean-checks)。论文第 8.1 节中经核验的命题直接使用匹配代价表述，[补边不等式](CliqueCompletion.lean)是其中一步。

### 算法与特殊情形

| 材料 | 草稿中的结论及限制 | 复核入口 |
| --- | --- | --- |
| [红块与端点计数](counts/README.md) · [证明](counts/theory.md) · [论文选读](counts/routes.md) | 以平衡方程消元后的维数为参数。用 [EM-04](../tasks/EM-04.md#中文) 的三种改变量检验极值匹配拼接。 | [算法](counts/block_counts.py) · [构造](counts/stress.md) · [核验](counts/verify_solver.py) |
| [固定有限阿贝尔群](fixed-group.md) · [English PDF](output/pdf/fixed-group.pdf) · [TeX](fixed-group.tex) | 在二分图上确定性地构造每个可达和的匹配。多项式次数可以依赖群。复核[端点引理](../tasks/EM-09.md#中文)、[墙内接路](../tasks/EM-10.md#中文)或[自适应搜索](../tasks/EM-11.md#中文)。 | [程序](fixed_group.py) · [测试](test_fixed_group.py) · [匹配](verify_groups.py) · [子式](verify_transfer.py) · [墙](verify_wall.py) |
| [红端点计数](profiles.md) · [English PDF](output/pdf/profiles.pdf) · [TeX](profiles.tex) | 沿用 [NickGuAI 的提案](https://github.com/fermionoid/deterministic-exact-matching/pull/1)，求出完整仿射包，用加上目标等式后的维数作参数。 | [算法](profiles.py) · [整数搜索](integer_sections.py) · [测试](test_profiles.py) · [核验](verify_profiles.py) · [插图](draw_profiles.py) |
| [不同总权值](span.md) · [English PDF](output/pdf/span.pdf) · [TeX](span.tex) | 二分图上按可达权值的跨度或种数参数化的算法草稿。即使目标很小，这两个参数仍可能很大。 | [算法](span_matching.py) · [流](span_flow.py) · [压缩](few_totals.py) · [测试](test_span.py) · [核验](verify_span.py) · [插图](draw_span.py) |
| [达到匹配缺额下界的情形](gammoid.md) · [PDF](output/pdf/gammoid.pdf) · [TeX](gammoid.tex) | 在一般图中区分基础边和特殊边。若所选基础边构成基础图的最大匹配，可按还需的特殊边数参数化，列出所有可达红边数。核心是同一个 gammoid 中保留代表元组的候选定理。 | [不交路径](gammoid.py) · [匹配](tight_matching.py) · [测试](test_gammoid.py) · [复核](verify_gammoid.py) · [插图](draw_gammoid.py) |
| [少量不交路径与奇块](cut-covers.md) · [PDF](output/pdf/cut-covers.pdf) · [TeX](cut-covers.tex) | 用单终点割把可同时连接的元组覆盖成若干个笛卡尔积。在 Birkhoff–von Neumann 图上可以按总权值跨度或种数参数化。另一个算法处理稳定集外有多个奇阶因子临界块、边权受限的情形，参数是每块分配一条外接边后多出的条数。 | [割](cut_profiles.py) · [二分双覆盖](fractional_span.py) · [奇块](odd_blocks.py) · [测试](test_cut_covers.py) · [复核](verify_cut_covers.py) · [插图](draw_cut_covers.py) |
| [有界改变量](bounded-change.md) | 限制每个可翻转交替环的改变量，两种近端搜索证明。 | [实现](cycle_step.py) · [测试](test_cycle_step.py) |
| [加法关系分块](additive-blocks.md) | 一般图中若所有非零绝对改变量间均无 $a+b=c$，可由极值匹配插值。上界集合是输入承诺。 | [实现](cycle_step.py) |
| [三种改变量](hexagon.md) | 可达点填满一个整数六边形。怎样高效优化两条斜边仍然开放。 | [代码](hexagon.py) · [核验](verify_hexagon.py) · [测试](test_hexagon.py) |
| [向量插值](vector-projection.md) → [有限种改变量](finite-types.md) | 固定向量维数和变化界时的一般图方法。限制种数的第一版证明针对二分图。 | [秩检验与 Petersen 变体](verify_lift.py) |
| [删六个点与模 3 匹配](bvn3.md) · [English PDF](output/pdf/bvn3.pdf) · [TeX](bvn3.tex) | Birkhoff–von Neumann 图上删六个点的界，以及避开两个群元素的算法。 | [算法](bvn3.py) · [局部表](verify_ports.py) · [另一实现](audit_ports.py) · [小图](verify_bvn3.py) · [测试](test_bvn3.py) |
| [Birkhoff–von Neumann 图](solid.md) · [English PDF](output/pdf/solid.pdf) · [TeX](solid.tex) | 完美匹配的整数关系，以及把有限种改变量的算法扩展到 Birkhoff–von Neumann 图的推导。 | [代码](solid.py) · [枚举](verify_solid.py) · [Smith 标准形](smith_solid.py) · [测试](test_solid.py) |
| [删点后的完美匹配](holes.md) · [English PDF](output/pdf/holes.pdf) · [TeX](holes.tex) | 一般图删点后余图等权，时间界中的次数依赖删点数。 | [程序](holes.py) · [测试](test_holes.py) · [核验](verify_holes.py) |

### 行列式与 Birkhoff 图

| 笔记 | 结论与限制 | 代码与核验 |
| --- | --- | --- |
| [内部目标相消](interior.md) | 十二行完整棋盘的每种红边数都可达。1,408 个一红匹配会在特定赋权下两两相消。 | [生成器](interior.py) · [系数](verify_interior.py) · [测试](test_interior.py) |
| [Birkhoff 图](birkhoff.md) · [English PDF](output/pdf/birkhoff.pdf) · [TeX](birkhoff.tex) | 独立数猜想的候选证明和[定量加强](birkhoff-quant.md)。[Lean 证明](even-cycle.md)覆盖偶数加权和。 | [代码](birkhoff.py) · [边条](verify_birkhoff.py) · [级数](check_characters.py) · [测试](test_birkhoff.py) · [插图](draw_birkhoff.py) |
| [加法标号](beyond-two.md) · [English PDF](output/pdf/beyond-two.pdf) · [TeX](beyond-two.tex) | 只禁止长度为 4 的倍数的平衡环，提出碰撞概率的指数底数严格大于 2 的界。 | [计算](phase.py) · [核验](verify_phase.py) · [测试](test_phase.py) · [插图](draw_phase.py) |
| [七行构造](affine-family.md) | 对任意至少七阶的规模和任意内部目标，都有一张图会被该固定判据漏掉。 | [生成器](affine_family.py) · [插值](interpolate.py) · [对照](verify_interpolation.py) · [测试](test_interpolate.py) |
| [行列式赋权](affine-slice.md) | 一个具体的赋权判据会把 192 个解全部消掉。行编号影响结果。 | [整数系数核验](verify_affine.py) |

### 匹配扩展

| 笔记 | 结论与限制 | 代码与核验 |
| --- | --- | --- |
| [截住游走](walks.md) · [English PDF](output/pdf/walks.pdf) · [TeX](walks.tex) | 流量的五次上界、公共秩界和有限群分隔集。 | [换基](ascent.py) · [有限群](group_walk.py) · [测试](test_walks.py) · [核验](verify_walks.py) |
| [匹配扩展](layered.md) · [English PDF](output/pdf/layered.pdf) · [TeX](layered.tex) | 用费用分层流量给出充分条件，并刻画一种秩障碍。 | [分层](layered.py) · [秩](transfer_cost.py) · [测试](test_layered.py) · [流量复查](verify_layered.py) · [系数复查](verify_cost_rank.py) |
| [斜角](skew.md) · [English PDF](output/pdf/skew.pdf) · [TeX](skew.tex) | 无解实例的近二次秩下界，适用于最大度为 3 的简单图。 | [构图](skew.py) · [测试](test_skew.py) · [计数与秩](verify_skew.py) |
| [小增量的二分图匹配](spread.md) · [English PDF](output/pdf/spread.pdf) | 确定性选路和路径重接。返回非空截集时仍需进一步判定。 | [程序](spread.py) · [确定性选样本](reroute.py) · [测试](test_spread.py) · [核验](verify_spread.py) |

### 同余约束

**相关预印本。** [Minimum-cost perfect matchings with forbidden sums](https://arxiv.org/abs/2612.39145)（[PDF](https://arxiv.org/pdf/2612.39145)）给出了一般图上的确定性多项式时间算法，求解禁值个数固定时的最小费用完美匹配问题。边标签可以取自任意阿贝尔群。早期的二分图特例见[固定个数的禁值](small-support.md)。

| 笔记 | 结论与限制 | 代码与核验 |
| --- | --- | --- |
| [模 3](mod3.md) · [English PDF](output/pdf/mod3.pdf) | 二分图的模 3 判定与构造，推广至避开两个群元素。精确等式比同余要求更强。 | [算法](mod3.py) · [小图分类](verify_mod3.py) |
| [模 4](mod4.md) · [English PDF](output/pdf/mod4.pdf) · [TeX](mod4.tex) | 二分图上的四阶循环群算法。时间界含很大的常数。 | [实现](mod4.py) · [有限复核](verify_four.py) |
| [两条奇偶约束](klein.md) · [English PDF](output/pdf/klein.pdf) · [TeX](klein.tex) | Klein 四元群。若此稿和循环群情形成立，可推出严格 4 模整数规划的确定性可行性算法。 | [程序](klein.py) · [核验](verify_klein.py) |
| [固定两条边的模 3 猜想](two-pins.md) | 一般图上的开放问题。十个点以内有手工证明，十二个点有可复算的 SAT 检查。 | [五对边](verify_pins.py) · [公式](pins_cnf.py) · [测试](test_pins.py) |
| [固定个数的禁值](small-support.md) | 禁值个数固定，允许整数和模数随输入增长的坐标。 | [程序](small_support.py) · [测试](test_small_support.py) · [例子](verify_support.py) |
| [禁集](forbidden.md) → [Sidon 集](sidon.md) | 特殊禁集和小群归约。程序处理循环群。降阶后的实例由固定群算法接手。可显式设置 `fallback=False` 检查剩余实例。 | [判定与构造](forbidden.py) · [辅助算法](sidon.py) |
| [thin edge 引理](thin.md) → [模 5 分类](five.md) | 模 5 下避免三个指定值。证明用到固定规模的有限枚举。 | [分类复核](verify_five.py) · [测试](test_five.py) |

### 边染色

| 笔记 | 结论与限制 | 代码与核验 |
| --- | --- | --- |
| [两种匹配分解](unbounded.md) · [English PDF](output/pdf/unbounded.pdf) | 边染色重构和 toric ideal 的旁支结果，第 4 节讨论一种编码方案的局限。 | [程序](verify_toric.py) · [五正则样例](degree-five.csv) |

### 跑测试

在仓库根目录执行以下命令。建议使用 Python 3.10+。第一组只用标准库。验证脚本使用 `assert`，请保留 Python 的断言。

```sh
python3 -m unittest -v test_oracle
cd research
python3 -m unittest -v test_mod3 test_mod4 test_klein test_forbidden test_sidon test_five test_fixed_group test_small_support
python3 -m unittest -v test_interior test_birkhoff test_phase test_span
python3 verify_span.py
python3 verify_interior.py
python3 verify_birkhoff.py
python3 check_characters.py
python3 verify_phase.py
python3 verify_affine.py
python3 -m unittest -v test_interpolate
python3 verify_interpolation.py
python3 verify_toric.py
python3 verify_lift.py
python3 verify_five.py
python3 verify_mod3.py
python3 verify_four.py
python3 verify_klein.py
python3 verify_groups.py
python3 verify_transfer.py
python3 verify_wall.py
python3 verify_support.py
python3 -m unittest -v test_pins
python3 verify_pins.py
python3 -m unittest -v test_solid
python3 verify_solid.py
python3 -m unittest -v test_bvn3
python3 verify_ports.py
python3 audit_ports.py
python3 verify_bvn3.py
```

固定群程序会枚举群元素，[算法笔记](fixed-group.md)中的示例采用小群。

预期核对点如下。

- `verify_groups.py` 对照 10,883 个两行输入和 168 个较大样本。`verify_transfer.py` 核验 83,340 次行列式恒等式。`verify_wall.py` 检查 510 种边界和 2,560 种回绕调整。

- `verify_support.py` 对照两个独立选择上的 1,532 种禁集情形，并给出只保留两项关系会失败的实例。
- `verify_interpolation.py` 对照七行、八行、十一行输入及交换前两行后的每个系数。加 `--grid` 可检查两组构造共 150 个输入。
- `verify_affine.py` 找到 192 个解，正负号各 96 个。整数多项式的 56 个系数全部为零。
- `verify_toric.py` 检查 $3\le d\le12$ 的多组构造。一般的 $d$ 依赖笔记中的证明。
- `verify_ports.py` 与 `audit_ports.py` 用不同枚举方法核对同五个局部命题，均为内部复算。`verify_bvn3.py` 检查相对权值向量及更大的带符号例子。
- `verify_solid.py` 核对八点上有完美匹配的 4,649 张 BvN 图。装有 SymPy 时可运行 `python3 smith_solid.py`，在同一份图列表上用第二种方法复算。
- `verify_lift.py` 覆盖 $K_{4,4}$ 的 65,536 个子图和 $K_6$ 的 32,768 个子图，另有一个 12 点反例。
- `verify_five.py` 共检查 50,847 个扩张候选。分项结果见[分类表](five.md)。
- `verify_mod3.py` 中每侧 3 点时有一个例外。每侧 4、5 点时，程序按对称性归类检查，没有例外。
- `verify_four.py` 检查 15,625 个对角线标号固定为零的三行实例、36 种首末相遇顺序和 6 种分隔情形。实验覆盖不到理论上的大规模阈值。
- `verify_klein.py` 检查 729 组连接段集合、256 组支路偏移量、15,625 个三行输入和 195,632 种有效删点边界。

仍在 `research/` 目录时，一般图和小增量算法的测试额外需要 NetworkX。建议在虚拟环境内安装。

```sh
python3 -m pip install 'networkx>=3,<4'
python3 -m unittest -v test_cycle_step test_hexagon test_spread test_holes test_layered test_skew test_walks test_profiles test_gammoid test_cut_covers test_decision
python3 verify_decision.py
python3 profiles.py
python3 verify_profiles.py --extended
python3 verify_gammoid.py
python3 verify_cut_covers.py
python3 verify_hexagon.py
python3 verify_spread.py
python3 verify_layered.py
python3 verify_cost_rank.py
python3 verify_skew.py
python3 verify_walks.py
python3 verify_holes.py
```

复现时请区分代码中的回退搜索和定理给出的复杂度。`cycle_step.exact` 在没有提供改变量承诺时允许指数级搜索。`forbidden` 中显式使用 `fallback=True` 也可能调用指数级算法。小图对照不能代替证明。

### 复核 Lean 文件

使用 Lean 4.37.0，在本目录运行 `python3 -B verify_all_lean.py`。[核验记录](lean-audit.md)涵盖 93 份源码、223 份公理依赖报告，包含局部换边、四接口和赋权的证明。结论以各个形式化命题的前提为准。

### 用 Lean 检查有限判据

[范围与证明](even-cycle.md) · [源文件](EvenCycle.lean) · [脚本](verify_lean.py)

可用 Lean 4.37.0 检查 Birkhoff 图草稿中的偶数加权和。图论和特征标推导仍需审查。完整重放需要说明里列出的检查器。

```sh
python3 -B verify_lean.py
python3 -B verify_lean.py --full
```

### 重建英文 PDF

各篇英文 PDF 已在上表按主题列出。安装 ReportLab 和 Tectonic 后，在研究目录运行以下命令。

```sh
python3 -m pip install reportlab
python3 draw_figures.py
python3 draw_detour.py
python3 draw_four.py
python3 draw_klein.py
python3 draw_group.py
python3 draw_spread.py
python3 draw_layered.py
python3 draw_skew.py
python3 draw_birkhoff.py
python3 draw_phase.py
python3 draw_profiles.py
python3 draw_span.py
python3 draw_gammoid.py
python3 draw_cut_covers.py
python3 draw_cycle_covers.py
python3 draw_holes.py
python3 draw_bvn3.py
tectonic --outdir output/pdf bvn3.tex
python3 draw_solid.py
tectonic --outdir output/pdf solid.tex
tectonic --outdir output/pdf holes.tex
tectonic --outdir output/pdf spread.tex
tectonic --outdir output/pdf layered.tex
tectonic --outdir output/pdf skew.tex
tectonic --outdir output/pdf walks.tex
tectonic --outdir output/pdf birkhoff.tex
tectonic --outdir output/pdf beyond-two.tex
tectonic --outdir output/pdf profiles.tex
tectonic --outdir output/pdf span.tex
tectonic --outdir output/pdf gammoid.tex
tectonic --outdir output/pdf cut-covers.tex
tectonic --outdir output/pdf negative-cycles.tex
tectonic --outdir output/pdf fixed-group.tex
tectonic --outdir output/pdf mod3.tex
tectonic --outdir output/pdf mod4.tex
tectonic --outdir output/pdf klein.tex
tectonic --outdir output/pdf unbounded.tex
```

[Back to English](#english)
