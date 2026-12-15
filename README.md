# Deterministic Exact Matching

[English](#english) · [中文](#中文) · [Research index / 研究目录](research/README.md)

## English

I’m [@fermionoid](https://github.com/fermionoid). These are my independent research notes on **[Problem 1 from Chao Xu’s (许超) Open Problems page](https://chaoxu.prof/pages/open-problems.html)**. I use AI assistants to explore arguments, write code and cross-check calculations.

**The general problem remains open.** Given a finite undirected graph $G=(V,E)$, a set of red edges $R$ and an integer $r$, is there a deterministic polynomial-time algorithm to decide whether a perfect matching $M$ exists with

$$|M\cap R|=r\,?$$

Even a square shows why the exact count matters. Color its two horizontal edges red and the vertical ones blue. The minimum is 0 and the maximum is 2, but 1 is impossible.

### What I have so far

| Direction | Result and limit |
| --- | --- |
| [Fixed groups](research/fixed-group.md) · [PDF](research/output/pdf/fixed-group.pdf) | A proposed deterministic algorithm finds all attainable matching sums in bipartite graphs over any fixed finite abelian group. Its polynomial exponent depends on the group. |
| [Changes along alternating cycles](research/bounded-change.md) | In general graphs a fixed bound on each change gives a polynomial algorithm. For [three distinct change magnitudes](research/hexagon.md), one case still requires two boundary optimizations. |
| [Determinant cancellation](research/interior.md) | On a complete $12\times12$ board every red count occurs. All 1,408 matchings with one red edge cancel in a particular weighted determinant. This rules out that test. |
| [Birkhoff graph](research/birkhoff.md) · [PDF](research/output/pdf/birkhoff.pdf) | A proposed proof of [Coregliano and Jeronimo’s Conjecture 1.6](https://arxiv.org/pdf/2007.05841#page=4) on independent sets. A [separate bound](research/beyond-two.md) ([PDF](research/output/pdf/beyond-two.pdf)) goes beyond base two for additive edge labels. |

The gap I’m working on is how to retain the exact count as the graph grows. A modulus larger than the number of edges in a perfect matching would distinguish every possible count. The fixed-group running time gives no uniform polynomial bound for that choice.

**Evidence.** The drafts await independent review. The [Lean proof](research/even-cycle.md) checks the weighted-sum argument in the Birkhoff graph draft. The representation theory and the passage from the graph to that argument still need review. The Python experiments test finite instances.

### Reproduce two examples

Run these at the repository root with Python 3.10 or later. Both use only the standard library.

```sh
python3 oracle.py cases/square.json
python3 research/verify_interior.py
```

The [small-graph oracle](oracle.py) reports counts 0 and 2 for the [square](cases/square.json). The second command checks the 12-row example, its color reversal and two 13-row boards. The oracle has exponential worst-case cost.

[All notes, English PDFs, code and verification commands](research/README.md) · [Sources and attribution](reviews/README.md)

---

## 中文

我是 [@fermionoid](https://github.com/fermionoid)。这里记录我对 **Deterministic Exact Matching（确定性精确匹配）** 的独立研究。选题来自[许超（Chao Xu）的 Open Problems 第 1 题](https://chaoxu.prof/pages/open-problems.html)。我借助 AI 助手探索证明、编写程序和交叉核算。

**一般图上的原题仍然开放。** 给定有限无向图 $G=(V,E)$、红边集 $R$ 和整数 $r$，能否用确定性多项式时间算法，判断是否存在一个完美匹配 $M$，满足

$$|M\cap R|=r\,?$$

一个正方形就能说明“恰好”的难处。两条横边涂红，两条竖边涂蓝。最少能选 0 条红边，最多能选 2 条，却无法恰好选 1 条。

### 目前的进展

| 方向 | 结果与边界 |
| --- | --- |
| [固定群上的匹配](research/fixed-group.md) · [PDF](research/output/pdf/fixed-group.pdf) | 草稿给出一个确定性算法，能在二分图上求出任意固定有限阿贝尔群中的全部可达匹配和。多项式的次数依赖群。 |
| [沿交替环翻转](research/bounded-change.md) | 在一般图中，若每次翻转的红边数改变量有固定上界，就有多项式算法。只限制为[三种绝对改变量](research/hexagon.md)时，其中一类情形还有两条边界的优化问题没解决。 |
| [行列式相消](research/interior.md#中文) | 一张 $12\times12$ 的完整棋盘能取到所有红边数。恰用一条红边的 1,408 个匹配，在一组特定赋权下全部相消。这个例子排除了该判据。 |
| [Birkhoff 图](research/birkhoff.md) · [PDF](research/output/pdf/birkhoff.pdf) | 草稿给出 [Coregliano 和 Jeronimo 猜想 1.6](https://arxiv.org/pdf/2007.05841#page=4) 的候选证明。[另一篇](research/beyond-two.md)（[PDF](research/output/pdf/beyond-two.pdf)）利用边标号的加法结构，把这一变体的指数底数推过了 2。 |

我现在想解决的是，图变大后怎么保留精确计数。只要模数大于一个完美匹配的边数，不同红边数就能靠余数区分。但这样选模数，固定群算法的时间界就无法保证是统一的多项式。

**验证范围。** 以上草稿均待独立复核。[Lean 证明](research/even-cycle.md#中文)核验了 Birkhoff 图推导中的加权求和。表示论和从图论条件到这一步的推导仍需审查。Python 实验只覆盖有限实例。

### 复算两个例子

在仓库根目录运行，使用 Python 3.10 以上版本的标准库。

```sh
python3 oracle.py cases/square.json
python3 research/verify_interior.py
```

[小图验证器](oracle.py)会给出[正方形](cases/square.json)的可达计数 0 和 2。第二条命令核对十二行例子、它的换色版本和两张十三行棋盘。小图验证器最坏需要指数时间。

[完整笔记、英文 PDF、代码和复现命令](research/README.md#中文) · [来源与署名](reviews/README.md#中文)
