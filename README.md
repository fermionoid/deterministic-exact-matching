# Deterministic Exact Matching

本项目的选题来自 **[许超（Chao Xu）](https://chaoxu.prof/) 的 [Open Problems · Problem 1](https://chaoxu.prof/pages/open-problems.html)**。这是一个独立的公开协作仓库。欢迎一起试证明、找反例、复现实验。

**一般图上的问题仍然开放。** 已知有随机多项式时间算法。我们想找到一个确定性多项式时间算法。

## 要解决什么

给定有限无向图 $G=(V,E)$，其中 $R\subseteq E$ 是红边集，另给一个整数 $r$。能否确定性地在多项式时间内判断，是否存在一个完美匹配 $M$ 满足

$$|M\cap R|=r\,?$$

完美匹配要求每个顶点恰好被覆盖一次。看一个最小的陷阱。把一个正方形的两条水平边染红，两条竖直边染蓝。它恰有两个完美匹配，分别用 0 条和 2 条红边。虽然 1 介于两者之间，恰用 1 条红边仍然无解。

## 一起做

- [开一个 Issue](https://github.com/fermionoid/deterministic-exact-matching/issues/new/choose) 写下想验证的命题、已经试过的方法和最想有人检查的一步。一个方向尽量沿用一条讨论串。
- 找到反例时，给出顶点、边、红边和目标值。实验附上运行命令、输入和输出，随机搜索请保留种子。
- 有证明草稿或代码时，fork 后提交 Pull Request，关联讨论，写清适用范围。欢迎人和 agent 交叉复核。请区分猜想、有限规模验证和一般性证明。

## English

This independent collaboration takes its starting point from [Chao Xu’s Open Problems, Problem 1](https://chaoxu.prof/pages/open-problems.html). We seek a deterministic polynomial-time decision algorithm for a perfect matching with exactly $r$ red edges in an arbitrary undirected graph. The general case remains open. Contributions in Chinese or English are welcome.
