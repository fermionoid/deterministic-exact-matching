# Lean replay and scope

This is an internal replay of the project's formal statements. It does not certify the surrounding papers. An ordinary run of the Lean compiler on these sources needs no language model or model-service credential.

## Reproduce

Use Python 3.11 or newer and [Lean 4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0). Run in the research directory with the Lean executable on PATH. As with any build, review the sources before compiling unfamiliar changes. Lean files can run metaprograms.

~~~sh
python3 -B verify_all_lean.py
python3 -B verify_all_lean.py FourPorts PairClosure SectionPairing Palette Response OrderTrap FullRank
~~~

The first command compiles every checked-in Lean module in this snapshot. The second focuses on the nine recent modules including imported files. You can specify an absolute executable with `--lean` and request a detailed local record with `--output` or `--log`. The runner works from a fresh temporary object directory, discovers this repository's imports and treats warnings as errors. Every explicit `#print axioms` in the source must have a matching report. It accepts only the standard axioms `propext`, `Classical.choice` and `Quot.sound`, or a subset. See [Lean's guide to validating proofs](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

## Snapshot

The initial Windows CPU replay used CPython 3.13.17 and Lean 4.37.0, compiler commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. It split the first 80 files into six disjoint groups, at most three processes at a time, with one Lean thread per process. Subsequent runs checked the independent Palette, Response, OrderTrap and FullRank modules with the same compiler and runner. The nine newer files were also checked on macOS. No mathlib dependency is needed.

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
| **Total** | **84** | **139** | **All groups passed** |

These totals count files and requested dependency reports. There are many intermediate definitions and lemmas with no separate report. None of the reports used `sorryAx`. A statement with assumptions remains conditional on those assumptions. The checks do not identify the Python programs with the mathematical specifications. They do not prove a polynomial running time on general graphs, the algebraic geometry in the fixed-prime proof, the global plane drawing argument, the [trade and cover lower bounds](bundle/trade-barrier.md), or the probabilistic induction and [explicit list construction](bundle/explicit.md).

The new [hidden-factor argument](bundle/response-alphabet.md) and the [high-degree substitution](bundle/response-lift.md) remain mathematical drafts. Their proofs are outside this replay.

## Identifying the checked sources

The snapshot combines the 82 files in [ad3e6b4](https://github.com/fermionoid/deterministic-exact-matching/tree/ad3e6b49b73aa3729f4703bd2b92d082c2f7bda4/research) with OrderTrap.lean and FullRank.lean. Its source digest is `128909bbf619bc4cd9a8e6da7eb4de62bc769040abd489fcaeafa90eecfcf7f4`. To reproduce the digest with the original LF line endings, run the following from the research directory.

~~~python
from hashlib import sha256
from pathlib import Path

names = sorted(p.as_posix() for p in Path(".").rglob("*.lean")
               if not any(c.startswith(".") for c in p.parts))
rows = [f"{f} {sha256(Path(f).read_bytes()).hexdigest()}\n" for f in names]
print(len(names), sha256("".join(rows).encode()).hexdigest())
~~~

For later revisions the file and report counts can legitimately change. The command recomputes them from the current sources.
