# Cancellation at an interior red count · 内部目标上的行列式相消

[English](#english) · [中文](#中文) · [Generator / 构造](interior.py) · [Checks / 核对](verify_interior.py) · [Tests / 测试](test_interior.py)

## English

> **Research draft awaiting independent review.** The original question comes from [Chao Xu (许超), Problem 1](https://chaoxu.prof/pages/open-problems.html). We study fixed determinant tests as in [the Birkhoff graph draft](birkhoff.md). General deterministic Exact Matching remains open.

### A twelve-row example

Number rows and columns from zero. Color every edge of a complete bipartite graph blue (B) or red (R).

~~~text
BBRRRRRRBBRR
BRBRRRRRBBRR
RRRRRRRRBBRR
RBRBRRRRBBRR
RRBBRRRRBBRR
RRRRBBRRBBRR
RRRRBRBRBBRR
RRRRRRRRBBRR
RRRRRBRBBBRR
RRRRRRBBBBRR
BBBBBBBBRRBB
RRRRRRRRRRBB
~~~

Every red count from 0 through 12 is attainable. There are 1,408 perfect matchings with exactly one red edge. Put $x^{ij}y^{ij^2}z^{[ij\ {\rm red}]}$ at position $(i,j)$. The coefficients of $z^0$ and $z^1$ in the determinant both vanish identically. The coefficient of $z^2$ contains $+x^{352}y^{2588}$.

The explanation uses two squares of blue edges. Read rows $(0,1,3,4)$ against columns $(0,1,2,3)$, then rows $(5,6,8,9)$ against columns $(4,5,6,7)$. In local indices both squares have exactly the two blue permutations $(0,2,1,3)$ and $(1,0,3,2)$. Their quotient is a 4-cycle. The two exponent pairs are equal inside each square, giving $(17,43)$ in the first and $(159,937)$ in the second. At least one square stays intact in every target matching. Flip the first intact square. This pairs the terms into 704 opposite pairs.

### A general construction

Fix $1\le r<n$ and put $m=\min(r,n-r)$. Call the color required $m$ times red for the proof, reversing both colors if $r>n/2$. Choose $1\le d\le m$, set $q=m-d$ and suppose

$$h=(d+1)k,\qquad n=2s+q+h+t,\qquad 1\le s\le h,\qquad 0\le t<h.$$

Choose $d+1$ disjoint $k$-square blocks $C_i$ using disjoint row sets and disjoint column sets. Within each choose two permutations differing by one even cycle, with equal products of fixed blue factors in every test. Call their union $P_i$. Each $P_i$ has exactly two perfect matchings. All other positions in a block are red.

Split the remaining rows into a head $A$ of size $s+q$ and a tail $B$ of size $s+t$. The remaining columns have sizes $s$ and $s+q+t$ respectively. Use the following table. The last $t+1$ tail rows are distinguished.

| Rows | Head columns | Core columns | Tail columns |
| --- | --- | --- | --- |
| Head | Blue | Red | Red |
| Core $i$ | Blue | Blue on $P_i$ only | Red |
| First $s-1$ tail rows | Red | Blue | Blue |
| Last $t+1$ tail rows | Red | Red | Blue |

Every row and column sees at least $s$ edges of each color. In particular each core column sees its own blue edge and the first $s-1$ tail rows.

**Every matching with $q$ through $q+d$ red edges cancels.** Let $u$ be the number of core rows using a head column and let $v$ be the number of core rows using red edges. At least $q+u$ head rows have to use red. Thus a matching with $q+j$ reds has $u+v\le j$. At most $j$ blocks fail to use their own blue unions throughout. When $j\le d$ the first intact block is well defined. Flipping it preserves the set of intact blocks, reverses the sign and keeps all products fixed. The involution proves cancellation simultaneously in every field.

**Rank check.** In the matrix of blue factors alone, the head columns have rank at most $s$. Outside them, head rows are zero. Each core block has determinant zero and rank at most $k-1$. Adding the tail rows costs at most $s+t$ more. The total rank is at most $n-q-d-1$. Hence even a minor obtained by removing $b$ rows and $b$ columns has zero determinant coefficients at degrees $j$ with $j+b\le q+d$ when red entries carry $z$. Indeed a term of degree $j$ in the column expansion uses $n-b-j$ blue columns. This calculation uses the fixed factors on the surviving edges.

**All counts from $q$ to $n$ occur.** A minimum matching uses $s$ head pairs, $q$ extra head rows sent to tail columns, the blue cores and $s+t$ blue tail pairs. Leave the $q$ extra rows fixed for now. A swap means exchanging the columns of two chosen pairs.

1. Swap $s$ head pairs with $s$ tail pairs, using the first $s-1$ tail rows and one distinguished row. The remaining $t$ distinguished tail pairs and the $d+1$ core groups can be paired across groups, leaving at most one unused pair. Each swap adds two reds. Taking arbitrary subsets gives every even increment through the largest possible even increment.
2. For odd increments first swap one head pair with one core pair, adding one red. Swap the remaining $s-1$ head pairs with the first $s-1$ tail pairs. The remaining $t+1$ distinguished pairs and $h-1$ core pairs can again be paired across groups with at most one unused. All swaps after the first add two. This gives every odd increment except possibly $n-q$.

In each grouping of $h+t$ objects no part exceeds $\lceil(h+t)/2\rceil$ since $t<h$ and $k\le h/2$. Pairing from the two largest parts preserves this condition after deleting the pair. For the all-red matching, send all head rows to the tail, $s$ tail rows to the head, and shift each core to the next cyclically. The remaining $t$ distinguished rows take $t$ of the shifted destinations, sending the displaced core rows to the remaining tail columns.

### What this rules out

Let $R_i$ count distinct **joint** products on all blue permutations of the $i$-th square before coloring. For every fixed $d$ and large $n$, take $s=k=\lfloor(n-q)/(d+3)\rfloor$ and $t=n-q-(d+3)k$. Then $s$ is linear in $n$. If all $R_i$ are below $2^k e^{\eta\sqrt k}$, Theorem B of the [quantitative draft](birkhoff-quant.md) gives the required pairs on every block. The [additive estimate](beyond-two.md) strengthens this threshold to $(2+2^{-256})^k$. For $r>n/2$ use the original red factors instead.

Thus correctness at the given interior target requires at least one block with that many products. When every test has only polynomially many products per block this gives $\Omega_d(n/\log n)$ tests. The construction also makes the $d+1$ attainable coefficients nearest the chosen end vanish simultaneously for the **same** weights. A test that recomputes its factors from the whole input, or when asked about a different target, need not keep the same weights. The distance from the nearer end is $d$. This does not yield a lower bound on general algorithms.

Run these commands from this directory with Python 3.10 or later.

~~~sh
python3 -B interior.py
python3 -B -m unittest test_interior
python3 -B verify_interior.py
~~~

The last command checks the degree and interval claims in 139 parameter choices with two-row blocks. On four weighted instances it counts all matchings by subsets, enumerates the protected terms to check their partners and uses a separate signed cofactor recursion to compute the determinant coefficients over the integers. The larger examples have 13 rows and 12,672 target matchings each.

---

## 中文

> **研究草稿，待独立复核。** 选题来自[许超（Chao Xu）的第 1 题](https://chaoxu.prof/pages/open-problems.html)。这里研究 [Birkhoff 图草稿](birkhoff.md)里的固定行列式检测。一般图的 Deterministic Exact Matching 仍然开放。

### 十二行例子

看英文开头的红蓝矩阵，行列都从零编号。每一格都有边。红边数 0 到 12 全部可达，恰好一条红边的匹配有 1,408 个。给 $(i,j)$ 位置赋 $x^{ij}y^{ij^2}z^{[ij\text{ 红}]}$。行列式的常数项和一次项都恒为零。二次项则含有 $+x^{352}y^{2588}$。

只看两块蓝边。第一块用行 $(0,1,3,4)$ 和列 $(0,1,2,3)$，第二块用行 $(5,6,8,9)$ 和列 $(4,5,6,7)$。按块内顺序，两块都只有 $(0,2,1,3)$ 和 $(1,0,3,2)$ 两种全蓝排列，相差一个四循环。两种排列的指数和在第一块都是 $(17,43)$，在第二块都是 $(159,937)$。每个目标匹配至少有一块完整用上了这些蓝边。翻转编号最小的完整块，恰好把 1,408 项分成 704 对异号项。

### 一般构造

固定 $1\le r<n$，置 $m=\min(r,n-r)$。以下把需求量为 $m$ 的颜色叫作红色，若 $r>n/2$，最后交换红蓝。取 $1\le d\le m$，置 $q=m-d$，满足

$$h=(d+1)k,\qquad n=2s+q+h+t,\qquad 1\le s\le h,\qquad 0\le t<h.$$

选 $d+1$ 个 $k$ 阶方块 $C_i$，行集彼此不交，列集也彼此不交。在每块中选两个恰差一个偶长度循环的排列，要求在所有组预先给定的蓝边因子下，两排列的乘积均相同。记并为 $P_i$。并中只有这两个完美匹配。

剩余行分成 $s+q$ 个头部行与 $s+t$ 个尾部行，剩余列分成 $s$ 个头部列与 $s+q+t$ 个尾部列。按下表涂色。

| 行 | 头部列 | 核心列 | 尾部列 |
| --- | --- | --- | --- |
| 头部 | 蓝 | 红 | 红 |
| 核心块 $i$ | 蓝 | 仅 $P_i$ 为蓝 | 红 |
| 尾部前 $s-1$ 行 | 红 | 蓝 | 蓝 |
| 尾部后 $t+1$ 行 | 红 | 红 | 蓝 |

每行每列两种颜色的度数都至少为 $s$。特别是每个核心列在自己块里至少有一条蓝边，还得到尾部前 $s-1$ 行的蓝边。

**从 $q$ 到 $q+d$ 的项全部相消。** 设 $u$ 个核心行用了头部列，$v$ 个核心行用了红边。头部行至少要用 $q+u$ 条红边。若总红数为 $q+j$，则 $u+v\le j$。至多 $j$ 个核心块没能完整用上自己的蓝边并。只要 $j\le d$，就能翻转第一个完整块。完整块集合不变，符号相反，各组乘积不变。这在任意域中都能配对消去。

**秩的复核。** 仅保留蓝边因子。头部列贡献秩至多 $s$。其余列上，头部行全为零，每个核心块的行列式为零，秩至多 $k-1$，再加尾部至多 $s+t$。总秩不超过 $n-q-d-1$。因此即使删去任意 $b$ 行与 $b$ 列，再把红边因子乘 $z$，只要 $j+b\le q+d$，子式的 $j$ 次系数也必为零。按列展开时，每项还要用 $n-b-j$ 个蓝色列向量。这里沿用原边因子。

**从 $q$ 到 $n$ 没有缺口。** 最小匹配使用 $s$ 对头部行列、$q$ 条头部到尾部的红边、全蓝的各个核心块和 $s+t$ 对尾部行列。暂时固定 $q$ 条红边。以下交换一对匹配边的列。

1. 取头部 $s$ 对与尾部前 $s$ 对分别交换。剩下尾部 $t$ 对与 $d+1$ 个核心块的各对按组间配对，至多留下一对不用。每次交换都增加两条红边。选任意子集，得到全部偶数增量。
2. 先交换一对头部与一对核心，增加一条红边。其余 $s-1$ 对头部和尾部前 $s-1$ 对交换。剩余尾部 $t+1$ 对与核心 $h-1$ 对再次按组间配对，至多剩一对。后续每次交换都增加两条红边。这样奇数增量中至多漏掉 $n-q$。

两次组间配对都涉及 $h+t$ 个对象，最大组的大小至多 $\lceil(h+t)/2\rceil$，因为 $t<h$ 且 $k\le h/2$。每次从最大的两组各取一个配对，删除后二者仍满足这一条件。最后，全红匹配可以直接构造。把头部行送到尾部，尾部前 $s$ 行送到头部，各核心块循环移到下一块。剩下 $t$ 个尾部行占用 $t$ 个移位后的核心列，被挤走的核心行改用剩余的尾部列。

### 意味着什么

在给方块涂色之前，先用全部蓝边因子计算所有排列在各组测试下的**联合乘积**，第 $i$ 块共有 $R_i$ 种。若原来 $r>n/2$，则使用原红边因子。固定 $d$，取 $s=k=\lfloor(n-q)/(d+3)\rfloor$ 和 $t=n-q-(d+3)k$。当 $n$ 充分大时，$s$ 与 $n$ 同阶。若所有 $R_i$ 都小于 $2^k e^{\eta\sqrt k}$，由[定量加强稿](birkhoff-quant.md)的定理 B，每个块中都能找到所需排列对。[加法标号的新估计](beyond-two.md)将这一阈值提高到 $(2+2^{-256})^k$。

所以在给定内部目标上保证正确，至少一个块需要这么多联合乘积。如果每组在每块上都只有多项式种乘积，测试组数至少为 $\Omega_d(n/\log n)$。同一组因子还会让最靠近一端的 $d+1$ 个可达系数同时为零。若根据整张输入图改变赋权，或者换目标时重新选权，就未必沿用同一批因子。例子距离较近的端点为 $d$。这没有给出一般算法的时间下界。

用 Python 3.10 以上在本目录运行以下命令。

~~~sh
python3 -B interior.py
python3 -B -m unittest test_interior
python3 -B verify_interior.py
~~~

最后一个程序在两行核心块的 139 组参数下检查度数与可达区间。另对四张带权棋盘用子集法数完所有匹配，枚举受保护的匹配并检查配对，再独立用带符号的余子式递推计算整数系数。较大的两例各有 13 行和 12,672 个目标匹配。
