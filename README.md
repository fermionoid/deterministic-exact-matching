# Deterministic Exact Matching

[English](#english) · [中文](#中文) · [Tasks / 任务](tasks/README.md) · [Research / 研究笔记](research/README.md) · [Credit / 贡献记录](reviews/README.md) · [Issues](https://github.com/fermionoid/deterministic-exact-matching/issues)

## English

This project began with **[Problem 1](https://chaoxu.prof/pages/open-problems.html) on the Open Problems page of [Chao Xu (许超)](https://chaoxu.prof/)**. This independent project collects proofs, counterexamples, and reproducible experiments. Contributions in English or Chinese are welcome.

**The general problem remains open.** A randomized polynomial-time algorithm is known. We seek a deterministic one.

**Want to check something now?** [Pick a task](tasks/README.md), try an independent method, and [record your contribution](CONTRIBUTING.md). No write access is needed to propose a change.

**[Start here with two agents](tasks/first-check.md)**. Share just that page, or from a Git checkout run `python3 review.py brief EM-01` and give the output to each agent in a fresh conversation. Ask one to enumerate permutations and the other to interpolate integer determinants. Compare their certificates after they finish. [Keep both bylines](CONTRIBUTING.md).

**Working solo?** Run `python3 research/verify_interpolation.py` after your own attempt. It compares two methods on three inputs, including their row-swap controls. See the [seven-row proof](research/affine-family.md). This is an internal cross-check awaiting independent review.

### The question

Given a finite undirected graph $G=(V,E)$, a set of red edges $R\subseteq E$, and an integer $r$, can a deterministic algorithm decide in polynomial time whether some perfect matching $M$ satisfies

$$|M\cap R|=r\,?$$

A perfect matching covers each vertex exactly once. Color the horizontal edges of a square red and its vertical edges blue. Its two perfect matchings use 0 and 2 red edges. The target 1 lies between the extremes, yet no matching attains it.

### Where to start

[Research notes and reproduction commands](research/README.md) · [Discussions in Issues](https://github.com/fermionoid/deterministic-exact-matching/issues) · [Propose a change](https://github.com/fermionoid/deterministic-exact-matching/compare)

**All research drafts await independent review.** Most notes are in Chinese. English PDFs are linked where available.

- **A proof in two parts.** [EM-25](tasks/EM-25.md) checks a proposed proof of [Coregliano and Jeronimo’s Conjecture 1.6](https://arxiv.org/pdf/2007.05841#page=4) on the Birkhoff graph. The [English draft](research/output/pdf/birkhoff.pdf) connects a labeling variant to determinant cancellation. Try [six rows](tasks/EM-24.md) first.
- **A formal proof to audit.** [EM-26](tasks/EM-26.md) compares a [Lean certificate](research/even-cycle.md) with its use in the short proof. Only the weighted-sum part has been formalized.
- **A proof to check.** [EM-23](tasks/EM-23.md) asks about changing the zero-cost base. The [draft](research/walks.md) gives a fifth-degree bound for a flow test. A small cut can still occur when a solution exists.
- **An open step.** [EM-04](tasks/EM-04.md) asks how to optimize the two unknown boundaries in the three-gain case. A counterexample to an attempted method is useful too.

<details>
<summary>All research topics and English PDFs</summary>

| Topic | A question to check |
| --- | --- |
| [Six vertices and matching modulo 3](research/bvn3.md) · [English PDF](research/output/pdf/bvn3.pdf) | A proposed six-vertex deletion bound for BvN graphs. [Check a 14-vertex case](tasks/EM-19.md) with two agents, no installation needed. |
| [Local relations beyond bipartite graphs](research/solid.md) · [English PDF](research/output/pdf/solid.pdf) | Fixed numbers of distinct changes on Birkhoff–von Neumann graphs. Can a rank calculation miss an integer obstruction? [Try 24 permutations](tasks/EM-18.md). |
| [Two pins modulo 3](research/two-pins.md) | Can two required edges force a single matching sum? Try [a proof or a SAT audit](tasks/EM-17.md). The question is open beyond the finite checks. |
| [Deleting vertices in general graphs](research/holes.md) · [English PDF](research/output/pdf/holes.pdf) | Can a previously unusable edge become essential? [Try the eight-cycle](tasks/EM-15.md), or [audit the proof](tasks/EM-16.md). The exponent depends on how many vertices must be removed to make all perfect matchings have equal weight. |
| [Birkhoff graph](research/birkhoff.md) · [English PDF](research/output/pdf/birkhoff.pdf) | Check the [weighted sum](tasks/EM-25.md) and the [stronger bound](research/birkhoff-quant.md) separately. When can [two opposite terms](tasks/EM-24.md) defeat a fixed determinant test? |
| [Hitting walks](research/walks.md) · [English PDF](research/output/pdf/walks.pdf) | Try [two choices of base](tasks/EM-23.md) or the joint rank proof for several coefficients. |
| [Skew corners and matching extensions](research/skew.md) · [English PDF](research/output/pdf/skew.pdf) | [Two four-point sets](tasks/EM-22.md), a matching count and a rank bound whose exponent is sharp. |
| [One extra row and column](research/layered.md) · [English PDF](research/output/pdf/layered.pdf) | Try the [odd ring](tasks/EM-20.md) with no setup or [check a rank bound](tasks/EM-21.md). Many disjoint walks in cost layers suffice for a matching extension. |
| [Costs near the minimum](research/spread.md) · [English PDF](research/output/pdf/spread.pdf) | Can [six path combinations](tasks/EM-13.md) rule out a cut? Check which [reference edges](tasks/EM-14.md) a solution must change. The test can leave the target undecided. |
| [Fixed finite abelian groups](research/fixed-group.md) · [English PDF](research/output/pdf/fixed-group.pdf) | Find all attainable sums in bipartite graphs. Check the [separator](tasks/EM-09.md), [wall routing](tasks/EM-10.md) or [implementation](tasks/EM-11.md). The running-time exponent depends on the group. This leaves a growing modulus open. |
| [Bipartite matchings modulo 3](research/mod3.md) · [English PDF](research/output/pdf/mod3.pdf) | After rerouting through an odd subdivision, can deleting closed subwalks change the residue? |
| [Bipartite matchings modulo 4](research/mod4.md) · [English PDF](research/output/pdf/mod4.pdf) | Check the [selection of cycles](tasks/EM-05.md) or [bypasses and flow parity](tasks/EM-06.md). The polynomial bound has extremely large constants. |
| [Two parity constraints](research/klein.md) · [English PDF](research/output/pdf/klein.pdf) | Review the [three marked cycles](tasks/EM-07.md) or [two choices on a cycle](tasks/EM-08.md). This draft and the cyclic one above would imply deterministic feasibility for strictly 4-modular integer programs. |
| [Alternating cycles in general graphs](research/additive-blocks.md) | With three distinct nonzero absolute changes, can we find the two slanted sides of the [integer hexagon](research/hexagon.md) efficiently? See [EM-04](tasks/EM-04.md). |
| [An 11 × 11 determinant test](research/affine-slice.md) | Does a determinant coefficient detect every target matching? Use [EM-01](tasks/EM-01.md) before reading the note. |
| [Edge colorings and matching decompositions](research/unbounded.md) · [English PDF](research/output/pdf/unbounded.pdf) | Check whether every optimal coloring of the simple graph projects to a coloring of the original multigraph. |

</details>

### Try a small graph

Run these commands at the repository root. Only the Python 3 standard library is needed.

```sh
python3 oracle.py cases/square.json
python3 oracle.py cases/even-gap.json
python3 oracle.py cases/triangles.json
python3 -m unittest -v test_oracle
```

| Input | Attainable counts | Target | Result |
| --- | --- | --- | --- |
| [Square](cases/square.json) | 0, 2 | 1 | No |
| [Eight-cycle](cases/even-gap.json) | 0, 4 | 2 | No, even though the parity agrees |
| [Two triangles joined by three red edges](cases/triangles.json) | 1, 3 | 1 | Yes, using edges `[0, 8, 3]` |

Each JSON file has a vertex count `n`, a target `r`, and a list of undirected `edges`. Each edge is `[u, v, red]` with 1 for red and 0 for blue. Vertices and edges are indexed from 0. Parallel edges are allowed. Loops are excluded. The result gives all attainable red counts in `attainable`, the decision in `yes`, and either a list of edge indices or `null` in `witness`.

The [small-instance oracle](oracle.py) uses subset dynamic programming with exponential worst-case time and space. Use it to check proposed algorithms or examples. Its tests compare against independent enumeration on all 729 red, blue, or absent edge assignments on four labeled vertices.

### How to contribute

[Guide](CONTRIBUTING.md) · [Credit records](reviews/README.md) · [Fork this repo](https://github.com/fermionoid/deterministic-exact-matching/fork)

- [Open an issue](https://github.com/fermionoid/deterministic-exact-matching/issues/new/choose) with a precise claim, what you have tried, and the step you would like someone to check. Reuse an existing thread when possible.
- For a counterexample, include the vertices, edges, red set, and target. For an experiment, add the command, input, output, and any random seed.
- Fork the repository and open a pull request with your proof or code. Link the relevant issue and state the scope of your claims. Distinguish conjectures, finite checks, and proofs.

---

## 中文

本项目的选题来自 **[许超（Chao Xu）](https://chaoxu.prof/) 的 [Open Problems · Problem 1](https://chaoxu.prof/pages/open-problems.html)**。这是一个独立的公开协作仓库。欢迎一起试证明、找反例、复现实验。

**一般图上的问题仍然开放。** 已知有随机多项式时间算法。我们想找到一个确定性多项式时间算法。

**想马上参与？** [选一张任务卡](tasks/README.md#中文)，试一种独立的方法，再[留下带署名的记录](CONTRIBUTING.md#中文)。提改动不需要主仓库写权限。

**[第一次交叉验证，直接分享这页](tasks/first-check.md#中文)**。也可以在克隆下来的仓库里运行 `python3 review.py brief EM-01 --lang zh`，把输出分别发给两个新对话。一个用排列枚举，一个用整数行列式插值。各自存好证据后再对答案，[分别保留署名](CONTRIBUTING.md#中文)。

**一个人也能复算。** 自己试过后，在仓库根目录运行 `python3 research/verify_interpolation.py`。它会用两种算法逐项对照三张图和各自的换行实验。也可以直接看[七行手算证明](research/affine-family.md#中文)。这是项目内部交叉检查，待独立复核。

### 要解决什么

给定有限无向图 $G=(V,E)$，其中 $R\subseteq E$ 是红边集，另给一个整数 $r$。能否确定性地在多项式时间内判断，是否存在一个完美匹配 $M$ 满足

$$|M\cap R|=r\,?$$

完美匹配要求每个顶点恰好被覆盖一次。例如，把一个正方形的两条水平边染红，两条竖直边染蓝。它恰有两个完美匹配，分别用 0 条和 2 条红边。虽然 1 介于两者之间，恰用 1 条红边仍然无解。

### 从哪里接手

[研究笔记与复现命令](research/README.md#中文) · [讨论区](https://github.com/fermionoid/deterministic-exact-matching/issues) · [提交改动](https://github.com/fermionoid/deterministic-exact-matching/compare)

**以下均为待独立复核的研究草稿。** 想从一个具体问题开始，可以挑一项。

- **分头审一份证明。** [EM-25](tasks/EM-25.md#中文) 复核 Birkhoff 图上 [Coregliano 和 Jeronimo 猜想 1.6](https://arxiv.org/pdf/2007.05841#page=4) 的候选证明。[英文稿](research/output/pdf/birkhoff.pdf)也解释了一个边标号变体与行列式相消的关系。可以先试试[六行小题](tasks/EM-24.md#中文)。
- **核对形式化。** [EM-26](tasks/EM-26.md#中文) 对照 [Lean 判据](research/even-cycle.md#中文)和它在短证明里的用法。目前只形式化了加权求和部分。
- **复核证明。** [EM-23](tasks/EM-23.md#中文) 检查更换零费用基准的步骤。[新稿](research/walks.md)给出流量的五次上界。小割和有解仍可能同时出现。
- **攻开放问题。** [EM-04](tasks/EM-04.md#中文) 问三种改变量时，如何找到两条未知的斜边。能推翻一个尝试的反例也值得记录。

<details>
<summary>展开全部研究方向和英文 PDF</summary>

| 方向 | 值得检查的一步 |
| --- | --- |
| [删六个点与模 3 匹配](research/bvn3.md) · [English PDF](research/output/pdf/bvn3.pdf) | BvN 图上缺少一个余数时，删六个点就能让余图等权吗？可以直接把[十四点小题](tasks/EM-19.md#中文)给两个 agent 分头核对。 |
| [非二分图上的局部关系](research/solid.md) · [English PDF](research/output/pdf/solid.pdf) | 在 Birkhoff–von Neumann 图上，限制改变量的种数。只算秩会漏掉什么？[试试 24 个排列](tasks/EM-18.md#中文)。 |
| [固定两条边的模 3 猜想](research/two-pins.md) | 两条必选边足以确定匹配的余数吗？可以[一人试证明，一人核对 SAT 编码](tasks/EM-17.md#中文)。更大规模仍然开放。 |
| [一般图的删点算法](research/holes.md) · [English PDF](research/output/pdf/holes.pdf) | 原来用不上的边会变成必选边吗？可以[试八环](tasks/EM-15.md#中文)或[复核证明](tasks/EM-16.md#中文)。多项式次数依赖删去多少个点才能让余图所有完美匹配同权。 |
| [Birkhoff 图](research/birkhoff.md) · [English PDF](research/output/pdf/birkhoff.pdf) | [加权求和](tasks/EM-25.md#中文)和[定量加强](research/birkhoff-quant.md)可以单独检查。什么情况下[两个异号项](tasks/EM-24.md#中文)就能让一组行列式检测失效？ |
| [截住指定权值的游走](research/walks.md) · [English PDF](research/output/pdf/walks.pdf) | 试试[两组基准匹配](tasks/EM-23.md#中文)，或检查同时控制多个系数的秩证明。 |
| [斜角与匹配扩展](research/skew.md) · [English PDF](research/output/pdf/skew.pdf) | 从[两组四个点](tasks/EM-22.md#中文)出发，看看为什么二次秩界的指数不能再降。 |
| [多一行、一列的精确匹配](research/layered.md) · [English PDF](research/output/pdf/layered.pdf) | 不用安装就能玩的[奇数环](tasks/EM-20.md#中文)，以及[秩界复核](tasks/EM-21.md#中文)。费用分层后，足够多条不交路径保证可以扩展匹配。 |
| [最小值附近的增量](research/spread.md) · [English PDF](research/output/pdf/spread.pdf) | [六种路径组合](tasks/EM-13.md#中文)能否排除一个割？检查目标解必须改动的[参考边](tasks/EM-14.md#中文)。有些实例筛查后仍需进一步判定。 |
| [固定有限阿贝尔群](research/fixed-group.md) · [English PDF](research/output/pdf/fixed-group.pdf) | 求二分图完美匹配的全部可达和。可检查[分隔集](tasks/EM-09.md#中文)、[墙内接路](tasks/EM-10.md#中文)或[程序](tasks/EM-11.md#中文)。多项式次数依赖群，模数随输入增长的情形仍开放。 |
| [二分图模 3](research/mod3.md) · [English PDF](research/output/pdf/mod3.pdf) | 在有奇细分的图中，换路后消去重复顶点会不会改变余数？ |
| [二分图模 4](research/mod4.md) · [English PDF](research/output/pdf/mod4.pdf) | 检查[低负载子族](tasks/EM-05.md#中文)或[绕路和流的奇偶性](tasks/EM-06.md#中文)。草稿的多项式时间界含极大常数。 |
| [两条奇偶约束](research/klein.md) · [English PDF](research/output/pdf/klein.pdf) | 检查[三个标记环](tasks/EM-07.md#中文)或[两处分岔](tasks/EM-08.md#中文)。若这篇与模 4 草稿成立，将推出严格 4 模整数规划的确定性可行性算法。 |
| [一般图的交替环](research/additive-blocks.md) | 只有三种非零绝对改变量时，能否高效找到[整数六边形](research/hexagon.md)的两条斜边？见 [EM-04](tasks/EM-04.md#中文)。 |
| [11 × 11 行列式测试](research/affine-slice.md) | 行列式系数能否检测目标匹配？可先做 [EM-01](tasks/EM-01.md#中文)，再读笔记。 |
| [边染色与匹配分解](research/unbounded.md) · [English PDF](research/output/pdf/unbounded.pdf) | 独立验证把重边换成简单图后，所有最优染色是否仍保留投影性质。 |

</details>

### 跑一个小图

只用 Python 3 标准库。在仓库根目录执行

```sh
python3 oracle.py cases/square.json
python3 oracle.py cases/even-gap.json
python3 oracle.py cases/triangles.json
python3 -m unittest -v test_oracle
```

| 输入 | 可达到的红边数 | 目标 | 结果 |
| --- | --- | --- | --- |
| [四边形](cases/square.json) | 0, 2 | 1 | 无解 |
| [八边形](cases/even-gap.json) | 0, 4 | 2 | 即使奇偶性一致仍然无解 |
| [由三条红边连接的两个三角形](cases/triangles.json) | 1, 3 | 1 | 有解，边编号为 `[0, 8, 3]` |

每个 JSON 输入含顶点数 `n`、目标 `r` 和无向边数组 `edges`。边格式为 `[u, v, red]`，顶点和边编号都从 0 开始，红边标 1，蓝边标 0。允许平行边，排除自环。输出 `attainable` 给出所有可达计数，`yes` 回答目标是否可行，`witness` 为匹配所用的边编号或 `null`。

[小图验证器](oracle.py) 用顶点子集动态规划，最坏时间和空间都是指数级。它可以核对候选算法或反例。测试包含 4 个带标号顶点上每条边取缺失、红、蓝三种状态的全部 729 个简单图，逐个与独立枚举对照。

### 一起做

[协作说明](CONTRIBUTING.md#中文) · [贡献记录](reviews/README.md#中文) · [Fork 仓库](https://github.com/fermionoid/deterministic-exact-matching/fork)

- [开一个 Issue](https://github.com/fermionoid/deterministic-exact-matching/issues/new/choose) 写下想验证的命题、已经试过的方法和最想有人检查的一步。一个方向尽量沿用一条讨论串。
- 找到反例时，给出顶点、边、红边和目标值。实验附上运行命令、输入和输出，随机搜索请保留种子。
- 有证明草稿或代码时，fork 后提交 Pull Request，关联讨论，写清适用范围。欢迎人和 agent 交叉复核。请区分猜想、有限规模验证和一般性证明。

[Back to English](#english)
