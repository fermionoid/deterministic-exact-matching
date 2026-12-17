# From Exact Matching to strictly Δ-modular IP · 从精确匹配到严格 Δ 模整数规划

[English](#english) · [中文](#中文) · [Issue #3](https://github.com/fermionoid/deterministic-exact-matching/issues/3) · [PDF](transfer.pdf)

## English

**Candidate proof, awaiting independent review.** The proposed result is deterministic polynomial-time **feasibility and witness recovery** for every fixed positive Δ when the integer matrix has full column rank and all its nonzero maximal minors have absolute value Δ. It does not settle arbitrary linear optimization, general Δ-modular IP or unrestricted Exact Matching.

[Chao Xu pointed out the connection](https://github.com/fermionoid/deterministic-exact-matching/issues/3#issuecomment-7792668250). In response to @fermionoid's question, Codex developed this reconstruction and wrote the proofs and checks. The target and the [repository drafts at 777ae2817e4f](https://github.com/fermionoid/deterministic-exact-matching/tree/777ae2817e4f9a86ff0a06b2fe44d5fd02395312/research) were known, including the fixed-group proof, the order-four reduction in [klein.md](../klein.md) and the [prime-pinning draft](../prime-pinning/README.md). This is an internal, proof-aware investigation. It does not claim to reproduce Chao Xu's argument or establish priority.

### What to check

1. [Main transfer](tu-feasibility.md), especially §§2.4 and 3.3–3.4. Assuming the directed deletion statement in [fixed-group.md, Theorem 2](https://github.com/fermionoid/deterministic-exact-matching/blob/777ae2817e4f9a86ff0a06b2fe44d5fd02395312/research/fixed-group.md), can tables on three ports be combined at a balanced decomposition node? The argument has to preserve the sum of the two labels when exchanging positions. It must also recover assignments that change the removed blocks.
2. [Marker tree](marker-tree.md). Check how old marked triangles survive a split, how to handle three-edge bonds, and why the gluing of binary representations preserves the integer kernels after signing.
3. [Directed deletion](directed-deletion.md), especially §§D–E. There is a one-path obstruction to the literal union of whole rows and columns in §6 of the source draft. The proposed repair includes the intervening segments on exterior columns and rows. Both the closing paths and the attachment argument need this geometry checked.
4. [Reproducible checks](verification.md). The small-instance suites test the two center algorithms and one specified mixed decomposition. [Lean](TableCore.lean) checks local implications under explicit hypotheses. Neither supplies an end-to-end verification.

[Conditional optimization](conditional-optimization.md) and [non-strict cases](beyond-strict.md) are separate exploratory extensions. They are not inputs to the main proof. The [depth-four obstruction in Remark 24](https://doi.org/10.1007/s10107-024-02148-2) still applies to the earlier recursion.

## 中文

**待独立复核的候选证明。** 对每个固定正整数 Δ，目标是在整数矩阵满列秩、所有非零满阶子式绝对值均为 Δ 时，用确定性多项式时间判定可行性并构造整数解。任意线性目标优化、一般 Δ 模整数规划和不受限的 Exact Matching 仍未在这里解决。

[许超（Chao Xu）指出了这个联系](https://github.com/fermionoid/deterministic-exact-matching/issues/3#issuecomment-7792668250)。本稿由 @fermionoid 提出研究问题，Codex 在已知目标并阅读固定版本笔记后重新推导，撰写证明和核查代码。它属于项目内部研究，尚不能确认与许超的具体推导是否相同，不作优先权声明。

建议先看[主证明](tu-feasibility.md)中的三端口交换与边界恢复，再看[拟阵分解](marker-tree.md)怎样保留整数核，最后检查[删点定理](directed-deletion.md)对预留区域的修补。[复现说明](verification.md)列出了小实例、执行命令和 Lean 的验证范围。[有条件的优化结果](conditional-optimization.md)和[非严格情形](beyond-strict.md)单独讨论。
