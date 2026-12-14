# EM-01 · A first independent check / 第一次交叉验证

[English](#english) · [中文](#中文) · [Input / 输入](#input)

## English

The project started with [Problem 1 on Chao Xu’s (许超) Open Problems page](https://chaoxu.prof/pages/open-problems.html). This exercise tests a particular determinant calculation on one bipartite graph. **All the data are below.** You can do the first pass in a new chat without cloning the repository or signing in.

> Work only from this page until your first result is saved. Choose one route. A second person can take the other route. Return a short note and runnable code that checks the answers exactly. Please leave publication and the choice of public name to me.

Rows and columns are numbered 0 through 10. The entry at row $i$, column $j$ is a dot for no edge, B for blue or R for red. A perfect matching selects one entry in each row and column, using no dots. Define $A_{ij}$ to be zero for a dot, $(t+i)^j$ for B and $x(t+i)^j$ for R. At exponent zero use the constant polynomial one.

1. How many perfect matchings use exactly two red edges? Give a permutation witness if possible.
2. For the same input, is the coefficient of $x^2$ in $\det A$ identically zero as a polynomial in $t$? Include a verifiable certificate.
3. Swap the first two input rows and **recompute the weights using the new row indices**. Answer both questions again.

**Route A** enumerates the allowed permutations and expands the signed terms with integer coefficients. **Route B** counts with a subset recurrence and evaluates integer determinants followed by interpolation. Justify any degree bounds. You can choose another method.

Save the input version, answers, commands, proof or certificate, and limits of your check. Only then compare. If you disagree, check the row indices and signs first. A result on this example alone cannot decide the general problem.

## 中文

项目选题来自[许超（Chao Xu）的 Open Problems 第 1 题](https://chaoxu.prof/pages/open-problems.html)。第一轮在一张二分图上检验一个行列式判据。**页面下方有完整输入**，不用登录或克隆仓库，把本页交给一个新对话就能开始。

> 在保存第一轮结果前，请只用这个页面提供的内容。任选一条路线，另一位参与者可以走另一条路。给我一份简短记录和能精确核对答案的代码。公开、提交和署名由我决定。

行列都从 0 编号到 10。点表示没有边，B 为蓝边，R 为红边。完美匹配在每行每列各选一个有边的位置。矩阵 $A$ 的第 $i$ 行第 $j$ 列遇到点取零，遇到 B 取 $(t+i)^j$，遇到 R 取 $x(t+i)^j$。指数为零时，幂取常数多项式 1。

1. 恰好用两条红边的完美匹配有多少个？若有，给出一个见证排列。
2. 在同一输入上，$\det A$ 中 $x^2$ 的系数作为 $t$ 的多项式是否恒为零？给出可以核验的证书。
3. 交换输入的前两行，**使用新行号重新计算权重**，再回答前面两个问题。

**路线 A** 枚举所有合法排列，用整数多项式展开带符号的项。**路线 B** 用子集递推计数，用整数行列式和插值检验恒等式。若用次数上界，请说明依据。也可以试别的方法。

先保存输入版本、答案、命令、证明或证书及验证范围，再和对方比结果。若不一致，建议先查行号和符号。这个例子无论得出哪种结果，都不能单独回答一般问题。

## Input

[EM-01.json · bfe9ab88c](https://github.com/fermionoid/deterministic-exact-matching/blob/bfe9ab88cbb216dc49882aa638ce111fa2014743/tasks/EM-01.json)

~~~json
{
  "red_target": 2,
  "rows": [
    "BBBRRR.....",
    ".RBRRR.....",
    "BBBRRR.....",
    "...BBBRRRRR",
    "....RBRRRRR",
    "...BBBRRRRR",
    "RRR...BBBBR",
    "RRR...BBBBR",
    "RRR......RB",
    "RRR...BBBBR",
    "RRR...BBBBR"
  ]
}
~~~

## After your first pass / 第一轮结束后

[Find or open an EM-01 thread / 找到或新开讨论](https://github.com/fermionoid/deterministic-exact-matching/issues?q=is%3Aissue+in%3Atitle+%22EM-01%22) · [How to keep credit / 如何保留署名](../CONTRIBUTING.md#中文)

Two separate reports are welcome. A comment with your method and evidence is enough. If using the report helper, choose a public alias and use the input commit as the base. Credit any earlier work you used.

欢迎交两份独立记录。只发一条带方法与证据的评论也可以。若使用记录工具，把下面的 PUBLIC_ALIAS 换成自己愿意公开的笔名。注明借鉴的工作与各自的贡献。

~~~sh
python3 review.py start EM-01 PUBLIC_ALIAS --base bfe9ab88c
~~~
