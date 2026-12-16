# Bounded pinning modulo a fixed prime

## English

[SectionPairing.lean](../SectionPairing.lean) checks the linear algebra at the end of Lemma 9 and the ensuing annihilator implication. It assumes that the evaluation entries lift and that the full pairing satisfies the rank bound. The geometric construction, specialization and fixed-prime theorem remain outside this check.

A fresh Codex session reviewed Lemma 9 without the prior assessment. It saved an [initial argument](lemma9-blind-review/first.md) before reading the proof, then wrote a [report](lemma9-blind-review/report.md). The revised §5.3 clarifies the three domain and specialization points. Other steps remain outside this review.

[Proof draft](prime-pinning.pdf) · [TeX source](prime-pinning.tex) · [Referee question](referee-question.md) · [Original PR](https://github.com/fermionoid/deterministic-exact-matching/pull/2)

This is a proof-aware reconstruction for @fermionoid of [@syoummer's proposal at 467bfb7](https://github.com/syoummer/deterministic-exact-matching/tree/467bfb7dbcfee0308ecaa422be21a201e1560d1a/research/matching-notes). Codex assisted with the review, additional arguments and exposition. B, S, A, O and L are all developed in the manuscript. The draft awaits independent review. The full proof has not been formalized.

* Theorem 4 on pages 4–5 gives the array hypotheses and two Cauchy obstructions to weakening them.
* Lemmas 7–9 cover the common parameters, mixed denominator and exceptional fibre. The central rank comparison is on pages 11–13.
* Sections 6–10 cover the simultaneous extraction, kernel tests, effective threshold and bipartite case.
* Sections 11–16 give the graph argument. The induction closes on page 35.
* Section 17 covers the deletion algorithm, witnesses and the optimization corollary.

Build with **tectonic prime-pinning.tex** in this directory. The vector diagram is included and can be regenerated with **python3 -B map.py** using ReportLab.

The report refers to the original [geometry source](geometry.tex) before the three wording changes on lines 150, 153, 164 and 167. In excerpt 01 subtract 67 from lines 122–226 to find the corresponding source line. In 02 add 159 and in 03 add 168. The line numbers were preserved.

### Related drafts

* [Bounded degrees and the exceptional section](extensions/array-check.md) develops the preliminary geometric argument.
* [Component argument, integer consequences and a restricted instance](extensions/component.md) separates conditional statements from direct reductions.
* [Odd abelian p-groups](extensions/odd-groups.md) and [reopening in a quotient](extensions/reopening.md) are conditional extensions. The single-prime theorem alone does not establish them.

## 中文

[SectionPairing.lean](../SectionPairing.lean) 核验了引理 9 末尾的线性代数推理和随后用到的消去结论。前提是矩阵元素能逐项提升，且完整配对满足秩上界。几何构造、特化和固定素数定理本身仍待验证。

另一位 AI 审阅者在读原证明之前写下了[引理 9 的独立论证](lemma9-blind-review/first.md)，随后完成了[复核报告](lemma9-blind-review/report.md)。第 5.3 节已据此澄清三处表述。盲审只覆盖引理 9 及其应用。

[42 页英文证明稿](prime-pinning.pdf)重建了 @syoummer 的固定素数锁边定理。建议先读第 4–5 页的假设，再看第 11–13 页引理 9 和第 35 页的收尾。证明稿已写出五个前提的推导，待独立复核，全文尚未形式化。时间指数依赖素数，[许超列出的精确整数原题](https://chaoxu.prof/pages/open-problems.html)仍然开放。

[几何论证](extensions/array-check.md)与[整数目标的推论](extensions/component.md)另列。[奇素数幂群推广](extensions/odd-groups.md)和[商群上的删点递归](extensions/reopening.md)仍需单独验证。
