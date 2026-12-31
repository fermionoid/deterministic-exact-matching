# A missing residue and bounded pins in general graphs

[English](#english) · [中文](#中文) · [Finite checks](checks.md)

## English

**Proposal by [@syoummer](https://github.com/syoummer) for review.** Start with [EM-17](../../tasks/EM-17.md). If one residue modulo a prime $q$ is missing from the perfect matching sums, can we force a single residue by retaining a bounded number of edges of **any supplied perfect matching**? We propose a bound depending only on $q$. For $q=3$, EM-17 asks for the specific bound two and lets us choose the matching. We leave that bound open.

**Complete mathematical supplement.** Browse [all 367 sections by topic](archive/sections/README.md), the [catalogue of manuscripts, programs and internal reviews](archive/catalogue/README.md), or [26 reruns with output](archive/verification.md). The [archive guide](archive/README.md) explains which statements changed. Earlier, overlapping and unsuccessful approaches are included for comparison. The primary exhibits retain their original Chinese wording and notation.

### Suggested review order

1. [Pinning argument](prime-pins.md). The proposed induction uses five named inputs. Check the concentration step, the use of an odd-set decomposition, and the last surviving alternating cycle. The note proves the implication **conditional on those inputs**. The [proof guide](prime-guide.md) links the proposed arguments for all five, including the [corrected lift](archive/additive_lift.md).
2. [Algebra review](algebra-review.md). The main issues are the effective finite array statement in characteristic $q$ and the common deletion needed to lift edge equations. An eight-vertex obstruction explains a change to our argument.
3. [Algorithm](prime-algorithm.md). Assuming the bound and the [deletion result](../holes.md), enumerate small subsets of a reference matching, reopen their endpoints and recover witnesses. The polynomial degree depends on $q$. This gives no deterministic polynomial-time algorithm for arbitrary integer targets.
4. [Checks and coverage](checks.md). The six-vertex triangle example distinguishes a freely chosen reference from a supplied one. The finite oracle makes no claim of a complete search at twelve vertices.

### Separate arguments and comparisons

| Note | Contribution | Scope |
| --- | --- | --- |
| [Two odd cycles](odd-cycles.md) | A solution-preserving reduction with [code](odd_cycles.py) and an inverse map | Bijection at the requested target. Large omission counts outside the cutoff may create extra solutions. |
| [Exchanges and order three](exchanges.md) | Paired spanning trees, single-label exchanges and an integer matrix whose cube is the identity | Also gives a failure of a compressed search on 519 labels. |
| [Blue width](blue-width.md) | A deterministic parameterized algorithm with arbitrary red edges | Parameters are the requested red count and the treewidth or rank-width of the blue graph. |
| [Matching relations](relations.md) | A change of numbering for the quintic, a linear-size red/blue family of maximum degree three and a deletion example | Explicitly compares the existing [finite-types](../finite-types.md) and [two-hub](../unbounded.md) notes. |
| [Other methods](other-methods.md) | A cut-or-expansion lemma, a repair step and a budgeted variant | See the [algorithm guide](algorithm-guide.md) for the longer derivations, source code and limits of the experiments. |

### Provenance

The comparison uses [revision c7d1e2e](https://github.com/fermionoid/deterministic-exact-matching/tree/c7d1e2e7f23a1e1a047b08f6b3491aee748b83ce). We had seen @fermionoid's [two-pin question](../two-pins.md), [fixed-group proposal](../fixed-group.md), [deletion proposal](../holes.md) and the related constructions before assembling this submission. The fixed-group proposal already treats bipartite graphs and every fixed finite abelian group. We explicitly use the repository's formulations for the bipartite and deletion interfaces. The original problem is [Chao Xu's Problem 1](https://chaoxu.prof/pages/open-problems.html).

[@syoummer](https://github.com/syoummer) directed the investigation and selected the research goal. OpenAI Codex agents developed the arguments, wrote and ran the checks, compared the drafts, and prepared these English notes. All checks by those agents are internal. We make no priority claim. Earlier contributions retain the [repository's attribution](../../reviews/README.md).

## 中文

**[@syoummer](https://github.com/syoummer) 提交的研究提案，供审阅。** 从 [EM-17](../../tasks/EM-17.md) 出发，假设完美匹配的总权重在模素数 $q$ 下缺少一个余数。我们考察能否从任意指定的完美匹配中固定至多 $f(q)$ 条边，让保留这些边的所有完美匹配都同余。原题在模 3 时允许自由选择匹配，要求最多两条边。这个具体上界仍然开放。

[完整数学附录](archive/README.md)保留[全部 367 节原稿](archive/sections/README.md)，另有[专题手稿、代码与内部审查索引](archive/catalogue/README.md)和[26 项复现记录](archive/verification.md)。已知重复、反例、失败路线和修订均保留供比对。

建议先读[固定边论证](prime-pins.md)列出的五项前提和[代数审查说明](algebra-review.md)中的八点反例，再看[条件算法](prime-algorithm.md)和[有限核验](checks.md)。算法依赖仓库的删点结果，时间指数随模数变化，一般图指定整数红边数的问题仍未解决。

附录分别给出[两个奇圈的逐解归约](odd-cycles.md)、[蓝图宽度与目标红数的参数算法](blue-width.md)、[已有构造的编号对应及扩展](relations.md)和[穿割分治与预算近似的研究说明](other-methods.md)。另见[五项前提的证明导读](prime-guide.md)、[交换结构与三阶变换](exchanges.md)和[算法与复现指南](algorithm-guide.md)。

方向和研究目标由 [@syoummer](https://github.com/syoummer) 确定。OpenAI Codex 协助推导、编程、测试、比对和撰稿。核验均为内部检查。原有工作的贡献者与来源见[仓库署名页](../../reviews/README.md)。本提案不主张首创。
