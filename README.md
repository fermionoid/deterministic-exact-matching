# Deterministic Exact Matching

[![arXiv:2612.39145](https://img.shields.io/badge/arXiv-2612.39145-b31b1b.svg)](https://arxiv.org/abs/2612.39145)

[English](#english) · [中文](#中文) · [Research index / 研究目录](research/README.md)

## English

**An experiment in collaborative mathematics with AI agents.** We started with [Problem 1 on Chao Xu’s (许超) Open Problems page](https://chaoxu.prof/pages/open-problems.html). We each work with our own AI agents to explore proofs and look for counterexamples, then compare arguments and rerun each other’s experiments.

### Paper

**[Minimum-cost perfect matchings with forbidden sums](https://arxiv.org/abs/2612.39145)**<br>
Yu Gu, Simin You, Ruijia Zhang · December 2026 · [PDF](https://arxiv.org/pdf/2612.39145) · [BibTeX](#bibtex)

Our work on Exact Matching led us to ask what happens when the sum of the edge labels must avoid a set of forbidden values. For any fixed number of forbidden values, we give a deterministic polynomial-time algorithm that finds a minimum-cost perfect matching satisfying this constraint or reports that none exists. The algorithm works on general graphs with labels in any abelian group.

### Exact Matching

**The general problem remains open.** Given a finite undirected graph $G=(V,E)$, a set of red edges $R$ and an integer $r$, is there a deterministic polynomial-time algorithm to decide whether some perfect matching $M$ satisfies $|M\cap R|=r$?

Even a square shows why the exact count matters. Color its two horizontal edges red and the vertical ones blue. The minimum is 0 and the maximum is 2, but 1 is impossible.

The README files are bilingual. We use English for technical notes, proofs and reproducible checks.

### A smaller instance with exactly the same answer

**268 vertices → 40 vertices.** In our [worked example](research/degree-gap.md#93-a-round-trip), both graphs admit perfect matchings with exactly 1 or 3 red edges. Neither admits one with exactly 2.

The draft reduces a given target in polynomial time to **one equivalent instance on $O(c+1)$ vertices**. For a graph with $n$ vertices, $c$ measures how far the degree sum of a nonadjacent pair can fall below $n$. Take the largest such shortfall, or zero if there is none.

- **Running time.** Subset search on the smaller graph costs $2^{O(c)}$ times a polynomial in the input size. This gives a deterministic polynomial-time algorithm for minimum degree at least $n/2-O(\log n)$.
- **How far this goes.** [Goel’s preprint](https://arxiv.org/abs/2612.04427) would allow any fixed power of $\log n$ in place of $\log n$. The [reverse construction](research/degree-gap.md#9-a-linear-reduction-in-the-reverse-direction) embeds any $h$-vertex instance with an ordinary perfect matching at $c=3h$.

[Draft PDF](research/output/pdf/degree-gap.pdf) · [Online proof](research/degree-gap.md) · [Code](research/degree_kernel.py) · [Lean lemmas](research/Kernel.lean) · [Verification scope](research/degree-gap.md#102-formal-checks)

Lean checks selected lemmas. The full reduction awaits independent review.

### A polynomial-time result at the half-degree threshold

[18-page proof draft](research/output/pdf/robust.pdf) · [Online proof](research/robust.md) · [Lean statement](research/Robust/Theorem.lean) · [Code](research/robust_search.py)

The draft gives a deterministic algorithm for every coloring when each pair of nonadjacent vertices has degree sum at least $n-c$, for fixed $c$. In particular, minimum degree $n/2-C$ suffices for every fixed $C$. The search can list all attainable counts and witnesses. Its polynomial exponent is large. [Lean checks the combinatorial statement](research/robust.md#11-what-lean-checks), including the bound on the number of vertices set aside. The time analysis and code are separate.

**Why the threshold matters.** Extending this to minimum degree $n/2-n^\gamma$ for any fixed $\gamma>0$ would solve the original question. A [padding reduction](research/robust.md#10-how-far-can-the-degree-threshold-be-relaxed) shows this even when every edge occurs in a perfect matching.

The draft also gives a [polynomially testable sufficient condition](research/robust.md#8-a-spectral-sufficient-condition-and-random-graphs) that holds with high probability in $G(n,\rho)$ for $\rho\ge n^{-1+\epsilon}$ and fixed $\epsilon>0$. On a qualifying graph the guarantee holds for all colorings at once. The arguments await independent review.

### A proposed subexponential bound for general graphs

[Read the 26-page proof draft](research/output/pdf/general-search.pdf) · [Proof online](research/general-search.md) · [Algorithm](research/general_search.py)

The draft gives a deterministic way to list all attainable red counts with one witness per count. The proposed bound is $2^{O(n^{3/4}\log^{5/2}(2n))}$ on general graphs of order $n$ after duplicate removal. A [later bipartite argument](research/residue-window.md) gives $2^{O(n^{2/3}\log^{5/3}(2n)(1+\log\log(2n))^{2/3})}$ for $n$ rows. It reserves short cycles to correct the red count modulo a suitable integer. Both bounds are superpolynomial and await independent review.

The key step is to leave two vertices exposed. A short augmenting path repairs the matching. If every such path is long, [a separator lemma](research/augment-separator.md) lets us split the graph after fixing a few edges. Finding the right edges still requires enumeration in this algorithm. The [checks](research/verify_general.py) cover finite instances.

**What Lean checks.** The [search theorem](research/Recovery/Theorem.lean) proves that on simple graphs every attainable count can be recovered within the stated pin budget and every reported count has a matching. It uses the [adaptive separator lemma](research/Separator/Adaptive.lean) and assumes exact local lists for the pieces solved separately. The [replay guide](research/recovery.md) explains the scope. The implementation and running time are outside the formal claim.

**Where the search gets stuck.** Even on a connected bipartite graph, [two target counts can require different choices](research/order-boundary.md). With one fixed order, at least one of the targets can require $\Omega(\sqrt n)$ pins. This lower bound concerns this specific decoder.

### Two ways to keep an assignment optimal

[13-page paper](research/output/pdf/negative-cycles.pdf) · [Lean scope](research/arc-formal.md) · [Proof for vertices](research/negative-cover.md) · [Proof for arcs](research/arc-cover.md) · [Related work](research/cycle-prior-art.md)

On a single red-blue board with 8,739 rows, making the same assignment optimal requires fixing 27 assigned positions or forbidding 108 alternatives. Both fractional costs are below four. The draft proves sharp worst-case gaps of order $\sqrt n$ and $n^{2/3}$ for these two covering programs on simple boards. The assignment is supplied in advance.

### Testing the original question

**What if a single split could remove all cancellation?** Our [equal-split reduction](research/bundle/halves.md) turns any instance into a graph where, on a yes input, some division into equal halves leaves exactly one perfect matching after all crossing edges are removed. Repeatedly matching a degree-one vertex to its neighbor recovers it. Finding the split still contains the original problem. [Split sizes](research/bundle/partitions.md) · [Lean scope](research/lean-audit.md)

**Same graph, different colours.** Three [6,772-vertex examples](research/bundle/serial.md) share the same edge positions and target 933. Two have solutions and one has none. Changing at most eight edge multipliers in the same way on each instance gives identical signed polynomials. With the layout known, doubling the same [45 entries](research/bundle/transfer.md) gives the right answer on all fourteen example colourings. After arbitrary relabelling, a [rank-two table](research/bundle/blind.md) still works on this family by changing all entries. [Which rank is needed?](research/bundle/rank-table.md)

**A test that needs no layout.** When a smaller graph has polynomially many exchange directions, a [rank-two test on its expanded graph](research/bundle/hidden.md) can work without knowing that smaller graph. The [growing-target example](research/bundle/hidden.md#6-a-growing-target-with-both-a-rank-obstruction-and-many-physical-trades) permits exponentially many physical exchanges.

**What can be fixed before seeing the graph?** A [new draft](research/bundle/palette.md) bounds how many distinct edge weights a universal list of Pfaffian tests needs. The upper bound proves such lists exist. Our [deterministic construction](research/bundle/explicit.md) still needs a bound on the number of elementary exchanges. [Lean](research/lean-audit.md) checks the local arithmetic.

The [general-graph solver](research/decision.py) takes a graph and one target. Its deterministic polynomial-time checks can return a matching, rule the target out, or stop with `unknown`. The default mode resolves any remaining uncertainty by branching. **We have no polynomial bound for that last step.**

The checks alone settled 153,431 target queries on 39,669 graph inputs in our [enumeration comparison](research/decision.md#9-reproduction). The [argument and limits](research/decision.md) explain what each check can establish. To try a case with exactly one solution among 424 perfect matchings, run the following from the repository root with Python 3.10+ and NetworkX 3.x.

```sh
python3 research/decision_cases.py rare > rare.json
python3 research/decision.py --probe rare.json
```

**A checkable negative answer.** On a 296-vertex graph, 105 and 107 red edges are possible but 106 is not. The [proof](research/learned-cuts.md) uses the target to remove blue edges before checking parity. The [verifier](research/learned_cuts.py) checks the [saved certificate](research/proof_shutters.json) with the Python standard library alone. The number of states can still grow exponentially on other graphs.

### Other research

| Direction | Result and limit |
| --- | --- |
| [Few attainable totals](research/span.md) · [Bipartite PDF](research/output/pdf/span.pdf) · [Extension](research/cut-covers.md) · [PDF](research/output/pdf/cut-covers.pdf) | The proposed algorithms list every attainable weight and one matching for each. On Birkhoff–von Neumann graphs, including bipartite graphs, the parameter can be the number of distinct totals or their span. For general graphs these bounds use the bipartite double cover. |
| [Fixed groups](research/fixed-group.md) · [PDF](research/output/pdf/fixed-group.pdf) | A proposed deterministic algorithm finds all attainable matching sums in bipartite graphs over any fixed finite abelian group. Its polynomial exponent depends on the group. |
| [Changes along alternating cycles](research/bounded-change.md) | In general graphs a fixed bound on each change gives a polynomial algorithm. For [three distinct change magnitudes](research/hexagon.md), one case still requires two boundary optimizations. |
| [Determinant cancellation](research/interior.md) | On a complete $12\times12$ board every red count occurs. All 1,408 matchings with one red edge cancel in a particular weighted determinant. This rules out that test. |
| [Birkhoff graph](research/birkhoff.md) · [PDF](research/output/pdf/birkhoff.pdf) | A proposed proof of [Coregliano and Jeronimo’s Conjecture 1.6](https://arxiv.org/pdf/2007.05841#page=4) on independent sets. A [separate bound](research/beyond-two.md) ([PDF](research/output/pdf/beyond-two.pdf)) goes beyond base two for additive edge labels. |

**One collaboration in progress.** In [PR #1](https://github.com/fermionoid/deterministic-exact-matching/pull/1), [@NickGuAI](https://github.com/NickGuAI) proposes counting red edges by block or their endpoints by type. The [follow-up draft](research/profiles.md) ([PDF](research/output/pdf/profiles.pdf)) finds additional equations shared by every perfect matching. On a 96-vertex example, they reduce seven free counts to zero for a fixed target.

A central difficulty is retaining the exact count as the graph grows. A modulus larger than the number of edges in a perfect matching would distinguish every possible count. The fixed-group running time gives no uniform polynomial bound for that choice.

**Evidence.** The drafts await independent review. The [Lean proof](research/even-cycle.md) checks the weighted-sum argument in the Birkhoff graph draft. The representation theory and the passage from the graph to that argument still need review. The Python experiments test finite instances.

### Reproduce two examples

Run these at the repository root with Python 3.10 or later. Both use only the standard library.

```sh
python3 oracle.py cases/square.json
python3 research/verify_interior.py
```

The [small-graph oracle](oracle.py) reports counts 0 and 2 for the [square](cases/square.json). The second command checks the 12-row example, its color reversal and two 13-row boards. The oracle has exponential worst-case cost.

[Research index and reproduction guide](research/README.md) · [Checks for a fresh agent](tasks/README.md) · [Contributors and sources](reviews/README.md)

---

## 中文

**这是一次人与 AI 协作的数学研究实验。** 选题来自[许超（Chao Xu）的 Open Problems 第 1 题](https://chaoxu.prof/pages/open-problems.html)，也就是确定性精确匹配。大家带着各自的 AI 助手，从不同方向尝试证明、寻找反例，再把推导和可复现的实验放到一起交叉验证。

### 论文

**[Minimum-cost perfect matchings with forbidden sums](https://arxiv.org/abs/2612.39145)**<br>
Yu Gu, Simin You, Ruijia Zhang · 2026 年 12 月 · [PDF](https://arxiv.org/pdf/2612.39145) · [BibTeX](#bibtex)

从精确匹配出发，我们研究了一个相关问题。如果只要求所选边的标签之和避开若干禁值，能否找到费用最低的完美匹配？只要禁值个数固定，我们就能在确定性多项式时间内找到最优解，或判定无解。算法适用于一般图，边标签可以取自任意阿贝尔群。

### 精确匹配原题

**一般图上的原题仍然开放。** 给定有限无向图 $G=(V,E)$、红边集 $R$ 和整数 $r$，能否用确定性多项式时间算法，判断是否存在满足 $|M\cap R|=r$ 的完美匹配 $M$？

一个正方形就能说明“恰好”的难处。两条横边涂红，两条竖边涂蓝。最少能选 0 条红边，最多能选 2 条，却无法恰好选 1 条。

各级 README 提供中英文介绍。研究笔记、证明和复现材料统一用英文。

### 把原题压缩成一道答案相同的小题

**268 个顶点 → 40 个顶点。** 在这个[压缩实例](research/degree-gap.md#93-a-round-trip)里，压缩前后都能找到恰好含 1 条或 3 条红边的完美匹配，也都找不到恰好含 2 条红边的完美匹配。

给定目标红边数，草稿中的算法能在多项式时间内把原题化成**一道只有 $O(c+1)$ 个顶点、答案相同的小题**。在有 $n$ 个顶点的图中，看每对不相邻顶点的度数之和比 $n$ 少多少，最大的缺口就是 $c$。没有缺口时取零。

- **运行时间。** 在小图上做子集搜索，总耗时为 $2^{O(c)}$ 乘以输入规模的多项式。因此，最小度达到 $n/2-O(\log n)$ 时，就有确定性多项式时间算法。
- **适用范围。** 若采用 [Goel 预印本](https://arxiv.org/abs/2612.04427)中的时间界，缺口可以放宽到 $\log n$ 的任意固定次幂。[反向构造](research/degree-gap.md#9-a-linear-reduction-in-the-reverse-direction)能把任意有普通完美匹配的 $h$ 顶点实例嵌入 $c=3h$ 的图中。

[英文证明稿](research/output/pdf/degree-gap.pdf) · [在线证明](research/degree-gap.md) · [代码](research/degree_kernel.py) · [Lean 引理](research/Kernel.lean) · [验证范围](research/degree-gap.md#102-formal-checks)

Lean 已核验部分引理，完整归约仍待独立复核。

### 最小度接近顶点数一半时的多项式算法

[18 页英文证明稿](research/output/pdf/robust.pdf) · [在线证明](research/robust.md) · [Lean 定理](research/Robust/Theorem.lean) · [代码](research/robust_search.py)

对任意固定常数 $c$，若每对不相邻顶点的度数和至少为 $n-c$，草稿给出了适用于任意涂色的确定性多项式算法。特别地，只要最小度至少为 $n/2-C$ 就够了，其中 $C$ 可以是任意固定常数。算法能列出所有可达红边数和对应匹配，但多项式的次数很高。[Lean 核验了组合命题](research/robust.md#11-what-lean-checks)，包括需要单独处理的顶点数上界。耗时分析和代码另行检查。

**这个门槛为什么重要。** 如果能把最小度条件放宽到 $n/2-n^\gamma$，哪怕只对一个固定的 $\gamma>0$ 成立，就能解决原题。[归约证明](research/robust.md#10-how-far-can-the-degree-threshold-be-relaxed)还保证构造图的每一条边都属于某个完美匹配。

草稿还给出了[可在多项式时间内检验的充分条件](research/robust.md#8-a-spectral-sufficient-condition-and-random-graphs)。对固定的 $\epsilon>0$，当 $\rho\ge n^{-1+\epsilon}$ 时，随机图 $G(n,\rho)$ 以高概率满足该条件。一旦图满足条件，结论对所有涂色同时成立。这些论证仍待独立复核。

### 一般图上的候选次指数时间界

[26 页英文证明稿](research/output/pdf/general-search.pdf) · [在线阅读](research/general-search.md) · [算法](research/general_search.py)

草稿给出一种确定性方法，列出所有可达红边数，并为每个数构造一个完美匹配。在 $n$ 个顶点的一般图上，去掉重复边后的候选时间界为 $2^{O(n^{3/4}\log^{5/2}(2n))}$。[后续二分图证明](research/residue-window.md)利用一批短环调整红边数的余数，把 $n$ 行情形的时间界改进到 $2^{O(n^{2/3}\log^{5/3}(2n)(1+\log\log(2n))^{2/3})}$。两个界都高于多项式，证明待独立复核。

关键步骤是暂时留下两个顶点不配对。如果有短增广路，就沿它恢复完美匹配。如果所有增广路都很长，[分解引理](research/augment-separator.md)说明只要固定少量边，就能把图拆开。算法仍需枚举该固定哪些边。[核验程序](research/verify_general.py)只检验了有限实例。

**Lean 核验了什么。** [搜索定理](research/Recovery/Theorem.lean)证明，在简单图上，每个可达红边数都能在给定的固定边预算内找回，返回的每个数也都有匹配。证明使用了[按规模计费的分解引理](research/Separator/Adaptive.lean)，前提是单独求解的部分能给出完整的局部计数表。[核验说明](research/recovery.md)列出适用范围和复算方式。程序实现和运行时间还在形式化证明之外。

**枚举卡在哪里。** 即使在连通二分图上，[两个目标红边数也可能需要不同的选择](research/order-boundary.md)。固定一套顺序时，至少有一个目标可能要指定 $\Omega(\sqrt n)$ 条边。这个下界只针对这套解码规则。

### 怎样让给定的匹配成为最优？

[13 页英文稿](research/output/pdf/negative-cycles.pdf) · [上下界的 Lean 核验范围](research/arc-formal.md) · [固定匹配边](research/negative-cover.md) · [禁用竞争边](research/arc-cover.md) · [文献对照](research/cycle-prior-art.md)

在同一张 8,739 行的红蓝棋盘上，要让给定的匹配成为最优，最少需要固定 27 个已选位置，或禁用 108 个竞争位置。两种分数解的代价都不到 4。草稿证明，在简单二分图上，两种线性规划的最坏整数与分数比值分别为 $\Theta(\sqrt n)$ 和 $\Theta(n^{2/3})$。这里的参考匹配已给定。

### 直接检验原题

**能否一次消掉所有抵消？** [等分归约](research/bundle/halves.md)能把任意输入变成一张新图。原题有解时，存在一种等分，删掉两边之间的边后，全图只剩一个完美匹配。反复把度数为 1 的顶点和它的邻居配对，就能读出答案。找到这种等分仍然和原题一样难。[划分大小](research/bundle/partitions.md) · [Lean 核验范围](research/lean-audit.md)

**同一张图，三种配色。** [三组 6,772 顶点的例子](research/bundle/serial.md)具有相同的边位置，目标都是 933。两组有解，一组无解。从全 1 赋权出发，对三组做同样的改权，每次最多改 8 条边，得到的带符号多项式却完全相同。已知原编号时，把固定的 [45 条边](research/bundle/transfer.md)的权值同时从 1 改为 2，就能判对这一组的全部 14 种非单色配色。即使顶点任意重排，[秩为 2 的表](research/bundle/blind.md)也能判对这组例子，代价是全部改权。[最低需要多高的秩？](research/bundle/rank-table.md)

**不告诉程序原图长什么样，能找到合适的权重吗？** 对[一类展开图](research/bundle/hidden.md)，只要底层小图的换边方向有多项式种，就能直接在展开图上使用秩 2 测试。即使[展开后的换边方式有指数种](research/bundle/hidden.md#6-a-growing-target-with-both-a-rank-obstruction-and-many-physical-trades)，结论仍成立。

**看图之前能先定好哪些测试？** [新稿](research/bundle/palette.md)给出了通用 Pfaffian 测试所需的边权种数。一般图上已证明这组测试存在，[确定性构造](research/bundle/explicit.md)仍要求不可再拆的换边方式只有多项式种。[Lean](research/lean-audit.md)核验了局部算术引理。

[一般图判定程序](research/decision.py)接受一张图和一个目标值。确定性多项式时间内的检查可以给出匹配、排除目标，或者返回 `unknown`。默认模式用分支搜索处理剩余情况。**我们还没有证明最后这步能在多项式时间内完成。**

在[枚举对照](research/decision.md#9-reproduction)中，程序无需分支搜索就判定了 39,669 个图实例上的 153,431 个目标。[英文说明](research/decision.md)给出各步的证明和局限。下面这个例子有 424 个完美匹配，其中恰好一个符合目标。在仓库根目录运行，需要 Python 3.10 以上版本和 NetworkX 3.x。

```sh
python3 research/decision_cases.py rare > rare.json
python3 research/decision.py --probe rare.json
```

**可以复核的无解证书。** 在一张 296 个顶点的图上，红边数可以是 105 或 107，却不能是 106。[证明](research/learned-cuts.md)先根据目标数排除不可能使用的蓝边，再检查奇偶性。[验证器](research/learned_cuts.py)只用 Python 标准库就能核对[保存的证书](research/proof_shutters.json)。换一张图，所需的状态数仍可能随规模指数增长。

### 其他进展

| 方向 | 结果与边界 |
| --- | --- |
| [可达总权值较少的情形](research/span.md) · [二分图 PDF](research/output/pdf/span.pdf) · [推广](research/cut-covers.md) · [PDF](research/output/pdf/cut-covers.pdf) | 草稿中的算法列出所有可达总权值，并为每个值给出一个匹配。在包含二分图的 Birkhoff–von Neumann 图类上，可以用总权值的种数或跨度作参数。对一般图，这些参数要在二分双覆盖上计算。 |
| [固定群上的匹配](research/fixed-group.md) · [PDF](research/output/pdf/fixed-group.pdf) | 草稿给出一个确定性算法，能在二分图上求出任意固定有限阿贝尔群中的全部可达匹配和。多项式的次数依赖群。 |
| [沿交替环翻转](research/bounded-change.md) | 在一般图中，若每次翻转的红边数改变量有固定上界，就有多项式算法。只限制为[三种绝对改变量](research/hexagon.md)时，其中一类情形还有两条边界的优化问题没解决。 |
| [行列式相消](research/interior.md) | 一张 $12\times12$ 的完整棋盘能取到所有红边数。恰用一条红边的 1,408 个匹配，在一组特定赋权下全部相消。这个例子排除了该判据。 |
| [Birkhoff 图](research/birkhoff.md) · [PDF](research/output/pdf/birkhoff.pdf) | 草稿给出 [Coregliano 和 Jeronimo 猜想 1.6](https://arxiv.org/pdf/2007.05841#page=4) 的候选证明。[另一篇](research/beyond-two.md)（[PDF](research/output/pdf/beyond-two.pdf)）利用边标号的加法结构，把这一变体的指数底数推过了 2。 |

**一个协作例子。** [@NickGuAI](https://github.com/NickGuAI) 在 [PR #1](https://github.com/fermionoid/deterministic-exact-matching/pull/1) 中提出先按块数红边，或按类型数红边端点。[后续草稿](research/profiles.md)（[PDF](research/output/pdf/profiles.pdf)）沿着这个思路，找出所有完美匹配都满足的额外等式。在一个 96 个顶点的例子里，给定目标后，自由变量由 7 个降到了 0 个。

一个核心难点是，图变大后怎么保留精确计数。只要模数大于一个完美匹配的边数，不同红边数就能靠余数区分。但这样选模数，固定群算法的时间界就无法保证是统一的多项式。

**验证范围。** 以上草稿均待独立复核。[Lean 证明](research/even-cycle.md)核验了 Birkhoff 图推导中的加权求和。表示论和从图论条件到这一步的推导仍需审查。Python 实验只覆盖有限实例。

### 复算两个例子

在仓库根目录运行，使用 Python 3.10 以上版本的标准库。

```sh
python3 oracle.py cases/square.json
python3 research/verify_interior.py
```

[小图验证器](oracle.py)会给出[正方形](cases/square.json)的可达计数 0 和 2。第二条命令核对十二行例子、它的换色版本和两张十三行棋盘。小图验证器最坏需要指数时间。

[研究笔记与复现命令](research/README.md#中文) · [给新 agent 的核验题](tasks/README.md#中文) · [贡献者与来源](reviews/README.md#中文)

## BibTeX

```bibtex
@misc{gu2026minimumcost,
  title         = {Minimum-cost perfect matchings with forbidden sums},
  author        = {Gu, Yu and You, Simin and Zhang, Ruijia},
  year          = {2026},
  eprint        = {2612.39145},
  archivePrefix = {arXiv},
  primaryClass  = {cs.DS},
  url           = {https://arxiv.org/abs/2612.39145}
}
```
