# Exact Matching research archive

[English](#english) · [中文](#中文) · [367 sections](sections/README.md) · [File catalogue](catalogue/README.md) · [Verification](verification.md)

## English

**Question.** Given a red and blue undirected graph and an integer $r$, can a deterministic polynomial-time algorithm decide whether a perfect matching uses exactly $r$ red edges? This collection leaves that question open. It preserves the mathematical work behind [the proposed results](../README.md), including unsuccessful approaches, counterexamples, overlapping results and corrections. The English guides explain how to read the source documents, which retain their original Chinese text and mathematical notation.

### Choose a starting point

| Question | Read first | Check against the source |
| --- | --- | --- |
| Does a missing residue force bounded pinning? | [Five inputs and their dependencies](../prime-guide.md) | [Pinning](prime_pin.md), [algorithm](general_prime.md), [§38](sections/038.md), [§§358–367](sections/358.md) |
| What changed after the alternating-path objection? | [Eight-vertex example](../algebra-review.md) | [Objection](ultra_review_301.md), [edge equations](ultra_review_302.md), [revised lift](additive_lift.md), [recheck](ultra_review_303.md), [algorithm review](ultra_review_304.md) |
| What is special about two odd cycles? | [The bijection](../odd-cycles.md) and [exchange proofs](../exchanges.md) | [§256](sections/256.md), [paired spanning trees](paired_ridges.md), [connectivity](ridge_connect.md), [order-three map](third_turn.md) |
| Which parameters yield deterministic algorithms? | [Blue width](../blue-width.md) and [algorithm guide](../algorithm-guide.md) | [Treewidth](blue_slots.md), [rank-width](blue_rankwidth.md), [hard budget](hard_budget.md), [porosity](porosity_algorithm.md) |
| What can fail in sign or lattice arguments? | [Preliminary constructions](foundations.md) and [relation comparisons](../relations.md) | [Affine cancellation](affine_counter.md), [§40](sections/040.md), [§113](sections/113.md), [§336](sections/336.md) |
| Which approaches reduce the general problem to another exact problem? | [Section index](sections/README.md) | [§27](sections/027.md), [§66](sections/066.md), [§299](sections/299.md), [§321](sections/321.md), [§347](sections/347.md), [§348](sections/348.md) |

### What the record means

* The [overview](overview.md) and the [367 numbered sections](sections/README.md) are the research notebook. A section is a unit of exposition. It can be a proof, experiment, question, counterexample, or a correction to a previous section.
* The [catalogue](catalogue/README.md) includes the preliminary note, 310 supporting manuscripts, 304 internal review reports, and the programs and data. Section numbers and review numbers differ. For example, review 304 addresses §367. Report verdicts record the checks of agents on this project. Words such as “independent” refer to separate derivations or implementations within that work. They carry no external endorsement.
* Some reports discuss successive drafts. Check the most recent correction and the named dependencies before relying on any result. Historical hashes and line numbers refer to the drafts examined. The notebook has been split at its section boundaries, links have been localized, and paths in reproduction commands have been normalized. [SHA256SUMS](SHA256SUMS) covers all 2,234 source exhibits in this edition, excluding the indexes, guides and rerun report.
* The proposed fixed-prime bound allows an exponent depending on the prime. It gives neither the two-edge bound in [EM-17](../../../tasks/EM-17.md) nor a polynomial bound for growing moduli. For §353, compare [Goel's preprint](https://arxiv.org/abs/2612.04427) for the stronger asymptotic bound. The bipartite and relation overlaps are discussed in [the submission overview](../README.md). We make no claim of priority.

### Reproduction

[Commands and captured results](verification.md) cover 26 selected checks, including the five initial checks. From this directory, one quick way to inspect the correction is

```sh
python3.11 -B ultra_check_301_routes.py
python3.11 -B ultra_check_302_edges.py
python3.11 -B ultra_check_304_ports.py
python3.11 -B ultra_check_304_cuts.py
```

The programs share a directory for sibling imports and relative data paths. Use a scratch copy for experiments that generate tables or overwrite fixtures. Check each report for the intended inputs, assertions, compiler switches, seeds and search limits. Some programs are long searches or auxiliary modules, and some model only a step of an algorithm. Optional dependencies include NetworkX, NumPy, HiGHS via `highspy`, Z3 and `python-flint`. Native helpers require compilation. The [algorithm guide](../algorithm-guide.md) separates end-to-end tests, component checks and fallback behavior.

[@syoummer](https://github.com/syoummer) directed this investigation. OpenAI Codex agents developed and checked the arguments and programs and prepared this edition. See the [comparison baseline](https://github.com/fermionoid/deterministic-exact-matching/tree/c7d1e2e7f23a1e1a047b08f6b3491aee748b83ce), [repository credits](../../../reviews/README.md) and [original problem](https://chaoxu.prof/pages/open-problems.html).

## 中文

一般无向图上，能否在确定性多项式时间内判定恰有 $r$ 条红边的完美匹配是否存在？本组手稿仍未解决这个问题。

[总览](overview.md)和[全部 367 节](sections/README.md)保留了正面结果、猜想、重复发现、失败路线、反例和修订。节数不代表定理数。[文件目录](catalogue/README.md)另列前篇、310 份专题手稿、304 份内部审查和配套程序与数据。正文和审查分开编号。审查中的“独立”指本项目内分开推导或另写核验程序。请以修订稿和后续复核为准。

建议从[素数模证明导读](../prime-guide.md)入手，对照[第 301 轮反例](ultra_review_301.md)、[修订后的统一升回](additive_lift.md)及[第 303 轮复核](ultra_review_303.md)。其他入口包括[双奇圈归约](../odd-cycles.md)、[交换与三阶变换](../exchanges.md)、[蓝图宽度](../blue-width.md)、[预算和穿割算法](../algorithm-guide.md)及[与已有构造的比较](../relations.md)。固定素数时的指数仍依赖模数，模三至多固定两条边的问题也仍待解决。

[复现记录](verification.md)列出 26 项实跑核验的命令和输出。[校验清单](SHA256SUMS)覆盖本版 2,234 份原始数学材料。原稿中的散列和行号对应当时的受审版本。程序可能依赖同目录文件，生成数据时建议使用副本。

[@syoummer](https://github.com/syoummer) 确定研究目标，OpenAI Codex 协助推导、编程、内部核验和整理。各项结果供审阅，不主张首创。
