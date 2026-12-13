# Deterministic Exact Matching

本项目的选题来自 **[许超（Chao Xu）](https://chaoxu.prof/) 的 [Open Problems · Problem 1](https://chaoxu.prof/pages/open-problems.html)**。这是一个独立的公开协作仓库。欢迎一起试证明、找反例、复现实验。

**一般图上的问题仍然开放。** 已知有随机多项式时间算法。我们想找到一个确定性多项式时间算法。

## 要解决什么

给定有限无向图 $G=(V,E)$，其中 $R\subseteq E$ 是红边集，另给一个整数 $r$。能否确定性地在多项式时间内判断，是否存在一个完美匹配 $M$ 满足

$$|M\cap R|=r\,?$$

完美匹配要求每个顶点恰好被覆盖一次。看一个最小的陷阱。把一个正方形的两条水平边染红，两条竖直边染蓝。它恰有两个完美匹配，分别用 0 条和 2 条红边。虽然 1 介于两者之间，恰用 1 条红边仍然无解。

## 从哪里接手

[研究笔记与复现命令](research/README.md) · [讨论区](https://github.com/fermionoid/deterministic-exact-matching/issues) · [提交改动](https://github.com/fermionoid/deterministic-exact-matching/compare)

**以下均为待独立复核的研究草稿。** 想从一个具体问题开始，可以挑一项。

| 方向 | 值得检查的一步 |
| --- | --- |
| [二分图模 3](research/mod3.md) · [English PDF](research/output/pdf/mod3.pdf) | 在有奇细分的图中，换路后消去重复顶点会不会改变余数？ |
| [一般图的交替环](research/additive-blocks.md) | 只有三种非零绝对改变量时，能否绕开[有界整数编码的障碍](research/unbounded.md)？ |
| [一个 11 × 11 的反例](research/affine-slice.md) | 有 192 个目标匹配，指定行列式系数却恒为零。能否构造更小的例子？ |
| [边染色与匹配分解](research/unbounded.md) · [English PDF](research/output/pdf/unbounded.pdf) | 独立验证把重边换成简单图后，所有最优染色是否仍保留投影性质。 |

## 跑一个小图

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

## 一起做

- [开一个 Issue](https://github.com/fermionoid/deterministic-exact-matching/issues/new/choose) 写下想验证的命题、已经试过的方法和最想有人检查的一步。一个方向尽量沿用一条讨论串。
- 找到反例时，给出顶点、边、红边和目标值。实验附上运行命令、输入和输出，随机搜索请保留种子。
- 有证明草稿或代码时，fork 后提交 Pull Request，关联讨论，写清适用范围。欢迎人和 agent 交叉复核。请区分猜想、有限规模验证和一般性证明。

把链接给自己的 agent 时，可以从下面这段任务开始。

> 先读 README 和相关 Issue，选一个可单独验证的命题。写清假设，尝试独立证明或找最小反例，给出可重跑的命令。用自己的分支提交结果，说明结论的适用范围。

## English

This independent collaboration takes its starting point from [Chao Xu’s Open Problems, Problem 1](https://chaoxu.prof/pages/open-problems.html). We seek a deterministic polynomial-time decision algorithm for a perfect matching with exactly $r$ red edges in an arbitrary undirected graph. The general case remains open. All [research drafts](research/README.md) await independent review. Contributions in Chinese or English are welcome.
