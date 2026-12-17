# Lean replay and scope

This is an internal replay of the project's formal statements. It does not certify the surrounding papers. An ordinary run of the Lean compiler on these sources needs no language model or model-service credential.

## Reproduce

Use Python 3.11 or newer and [Lean 4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0). Run in the research directory with the Lean executable on PATH. As with any build, review the sources before compiling unfamiliar changes. Lean files can run metaprograms.

~~~sh
python3 -B verify_all_lean.py
python3 -B verify_all_lean.py FourPorts PairClosure SectionPairing Palette Response OrderTrap FullRank Adjacent Serial Blind Halves CycleRing
~~~

The first command compiles every checked-in Lean module in this snapshot. The second focuses on the eighteen recent modules including imported files. You can specify an absolute executable with `--lean` and request a detailed local record with `--output` or `--log`. The runner works from a fresh temporary object directory, discovers this repository's imports and treats warnings as errors. Every explicit `#print axioms` in the source must have a matching report. It accepts only the standard axioms `propext`, `Classical.choice` and `Quot.sound`, or a subset. See [Lean's guide to validating proofs](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

## Snapshot

The latest Windows CPU replay compiled the entire snapshot from an empty object directory in one process with CPython 3.13.17 and Lean 4.37.0, compiler commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. It took about 62 seconds on the test machine. The table groups files by topic and counts each imported module once. All 223 reported declaration names were distinct. No mathlib dependency is needed.

| Root of a compilation group | Files including imports | Explicit axiom reports | Scope |
| --- | ---: | ---: | --- |
| [Robust.Theorem](Robust/Theorem.lean) | 73 | 32 | Combinatorial statements including [recovery](Recovery/Theorem.lean), [separators](Separator/Adaptive.lean) and the [degree-sum argument](robust.md#11-what-lean-checks) |
| [Kernel](Kernel.lean) | 1 | 22 | Selected steps of the [vertex reduction](degree-gap.md#102-formal-checks) |
| [EvenCycle](EvenCycle.lean) | 1 | 7 | Finite weighted-sum statements in the [Birkhoff graph work](even-cycle.md) |
| [PairClosure](PairClosure.lean) | 2 | 24 | Soundness of forbidden-pair inference and [Leading](Leading.lean), including the lowest nonzero digit and the implication from sign correction to decision |
| [SectionPairing](SectionPairing.lean) | 1 | 5 | The linear algebra in the [section comparison](prime-pinning/README.md), conditional on the lifting and rank hypotheses |
| [FourPorts](FourPorts.lean) | 2 | 11 | The four-port local sign rules and [SixSwitch](SixSwitch.lean), including the six-state obstruction to an affine bit |
| [Palette](Palette.lean) | 1 | 14 | Rigidity of the integer alphabet and local counting for the [two-endpoint test](bundle/palette.md) |
| [Response](Response.lean) | 1 | 12 | The vertex and colour identities, signed digits and strict product comparisons for the [shifted test](bundle/response.md) |
| [OrderTrap](OrderTrap.lean) | 1 | 7 | Local exponent and cancellation identities for the [fixed-order obstruction](bundle/order-trap.md) |
| [FullRank](FullRank.lean) | 1 | 5 | Target decoding and size of the selector in the [full-rank reduction](bundle/fullrank.md) |
| [Adjacent](Adjacent.lean) | 1 | 6 | Anchor flags, offsets and both [neighboring-count decoders](bundle/adjacent.md) |
| [Serial](Serial.lean) | 1 | 8 | [Local cancellation](bundle/serial.md), the product bound, and the extra missing-slot digit in the [uniform template](bundle/template.md) |
| [Blind](Blind.lean) | 1 | 9 | Square determinant, nondivisibility and the [vertex-prime criterion](bundle/blind.md) under the explicit expansion hypotheses, plus the path identity |
| [Halves](Halves.lean) | 1 | 10 | [Three-edge replacement](bundle/halves.md) with labelled slots, equal sides at the specified density, uniqueness and the normalization arithmetic |
| [CycleBound](CycleBound.lean) | 4 | 33 | [Arc rounding](arc-formal.md) on physical digraphs, including the directed layers, rotation, common offset, recursive charge and explicit cubic inequality |
| [CycleRing](CycleRing.lean) | 1 | 18 | [Lower examples](arc-formal.md#lower-bound-families) with the CycleBound imports counted above, exact integral optima and feasible fractional covers |
| **Total** | **93** | **223** | **All modules passed** |

These totals count files and requested dependency reports. There are many intermediate definitions and lemmas with no separate report. None of the reports used `sorryAx`. A statement with assumptions remains conditional on those assumptions. The checks do not identify the Python programs with the mathematical specifications. They do not prove a polynomial running time on general graphs, the algebraic geometry in the fixed-prime proof, the global plane drawing argument, the [trade and cover lower bounds](bundle/trade-barrier.md), or the probabilistic induction and [explicit list construction](bundle/explicit.md).

The [hidden-factor argument](bundle/response-alphabet.md) and the [high-degree substitution](bundle/response-lift.md) remain mathematical drafts. Their proofs are outside this replay. The [equal split](bundle/halves.md) has a formal proof for the second subdivision in an incidence model. The initial slot construction, the Python implementation and the optional high-connectivity variant have no end-to-end formal verification.

## Identifying the checked sources

The snapshot combines the 92 files in [589c7c4](https://github.com/fermionoid/deterministic-exact-matching/tree/589c7c45d3b0ac959639e508dd9218e909513fee/research) with CycleRing.lean. Its source digest is `289bbe4cf1b333a71ed4939ac0d5f493da7c9a8e19fe1033c146c9fcb8897f51`. To reproduce the digest with the original LF line endings, run the following from the research directory.

~~~python
from hashlib import sha256
from pathlib import Path

names = sorted(p.as_posix() for p in Path(".").rglob("*.lean")
               if not any(c.startswith(".") for c in p.parts))
rows = [f"{f} {sha256(Path(f).read_bytes()).hexdigest()}\n" for f in names]
print(len(names), sha256("".join(rows).encode()).hexdigest())
~~~

For later revisions the file and report counts can legitimately change. The command recomputes them from the current sources.
