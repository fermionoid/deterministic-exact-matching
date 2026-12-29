# Pinning and matching sums over abelian groups · 阿贝尔群上的匹配总值与固定边

[English](#english) · [中文](#中文) · [Reproducible checks](checks.md)

## English

**Proposals by [@syoummer](https://github.com/syoummer), with OpenAI Codex assistance.** The main question is how many vertices must be deleted from a labelled digraph so that the remaining cycle packing gains form a subgroup. All arguments here are for review. [Unrestricted deterministic Exact Matching](https://chaoxu.prof/pages/open-problems.html) remains open in these notes.

### Start with the deletion bound

[Polynomial deletion](polynomial-deletion.md) proposes an affirmative answer to [Bodine and Kerger, §1.4, second question](https://hexagonmath.org/pdf/2612.04119v2#page=11). For a finite abelian group of order at most $m$ and a missing gain, $m^{O(1)}$ vertex deletions suffice to make the attainable set of vertex-disjoint cycle packing gains **equal to a proper subgroup**. Loops, parallel arcs and the empty packing are allowed.

The main checks are the common stationary step for all endpoint sets, gluing three exterior potentials, and the quadratic charge for strongly connected components. The proof uses the linkage cut theorem of Bodine and Kerger and the first two stages of [Campos et al.](https://arxiv.org/abs/2611.34710v1). It gives an existence bound. The other notes can be read without assuming this improvement.

### Other results and dependencies

| Question | Proposed result | Where to check |
| --- | --- | --- |
| Bipartite graph, group of order $q$ | Deterministic $f(q)L^{O(1)}$ for the spectrum and a witness per sum, where $L$ is input length | [Finite-group algorithm](bipartite-fpt.md), especially §§5–8. Uses [BK Theorem 1.3](https://hexagonmath.org/pdf/2612.04119v2#page=5) with its existing bound |
| Bipartite graph, $k$ forbidden sums in any abelian group | Deterministic $f(k)L^{O(1)}$ under the preceding proposal | [Transport and a witness trap](forbidden.md). Compare [small support](../small-support.md) |
| General graph, $k$ forbidden sums | Deterministic XP assuming the proposed small-spectrum and reopening lemmas | [Reduction and proof map](general.md), [small spectrum](small-spectrum.md), [reopening](reopening.md), [Appendix A](geometry.md), [B](arrays.md), [C–D](separations.md) |
| General graph, fixed integer weights from 0 to $W$ | Single-exponential dependence on the Ore degree deficit. A separate bicritical padding construction | [Dense graphs](dense.md). The [existing red-blue kernel](../degree-gap.md) already implies the red-blue time bound |
| Which reference positions force the total to stay unchanged? | A fractional packing and a cover, conditional on a universal list of light matching differences | [Conditional reduction](cover.md). The universal list hypothesis is left open here |

### Follow-up to PR #2

[Two targeted checks](reconstruction.md) address Lemma 7 and the type 3 lift in §15.2 of [@fermionoid's reconstruction](../prime-pinning/README.md) of the [earlier submission](https://github.com/fermionoid/deterministic-exact-matching/pull/2). The point-record degree bound and the order of restricting parameters both matter. We read both arguments before comparison.

The comparison base is [437bec5](https://github.com/fermionoid/deterministic-exact-matching/tree/437bec55d3589f12e4ea5d81da67498deda4eb65). @syoummer directed the investigation. Codex agents developed arguments, compared them to the repository and cited papers, prepared these English drafts and ran the [finite checks](checks.md). All reviews by these agents are internal. See the [project credits](../../reviews/README.md). No claim of priority or independent certification is intended.

---

## 中文

**建议先审[有向圈打包的删点界](polynomial-deletion.md)。** 对阶至多为 $m$ 的有限阿贝尔群，若点不交有向圈打包的总值缺少某个群元素，稿件提出只需删除 $m^{O(1)}$ 个顶点，就能使剩余可达总值恰好构成真子群。该命题对应 [Bodine 和 Kerger 第 11 页的第二个问题](https://hexagonmath.org/pdf/2612.04119v2#page=11)。它依赖两篇近期预印本的结构定理，仍需独立审查。

[二分图参数算法](bipartite-fpt.md)只需已有的可计算删点界。若算法成立，[任意阿贝尔群上的禁值规避](forbidden.md)可把禁值个数放到多项式前的因子中。[一般图稿](general.md)另走小谱与重新开放两条引理，输入次数仍依赖禁值个数。几何和配对阵列的论证见附录。

[稠密图稿](dense.md)重点是有界整数权和任删两点仍有完配的反向构造。红蓝图的时间界已由仓库原稿覆盖。[近似覆盖](cover.md)是条件推论。[两处核对](reconstruction.md)回应上次 PR 中关于引理 7 和第 15.2 节的问题。[实验记录](checks.md)给出可复现的命令、种子和检查范围。

研究由 [@syoummer](https://github.com/syoummer) 主导，OpenAI Codex 协助推导、整理和测试。各项均为内部复核稿，一般图上任意指定红边数的确定性多项式时间问题仍然开放。
