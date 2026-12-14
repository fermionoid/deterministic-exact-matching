# A seven-row cancellation for every interior target · 从七行到任意内部目标

[English](#english) · [中文](#中文) · [Input / 输入](seven.json) · [Run / 复算](verify_interpolation.py)

## English

> **Research draft awaiting independent review.** The project starts from [Problem 1 on Chao Xu’s (许超) page](https://chaoxu.prof/pages/open-problems.html). We test the fixed weights of [Du, v3, Theorem 1.2](https://arxiv.org/pdf/2604.01571v3#page=3). The paper was [withdrawn](https://arxiv.org/abs/2604.01571v4). We make no priority claim.

**Claim.** For every $n\ge7$ and $1\le r<n$, there is an ordered bipartite brace on $n+n$ vertices with **exactly $8(n-7)!$ perfect matchings using $r$ red edges**, yet

$$[x^r]\det M(x,t)=0\quad\text{in }\mathbb Z[t].$$

Here $M_{ij}=(t+i)^j$ on a blue edge, $x(t+i)^j$ on a red edge, and zero otherwise. Indices start at 0. Thus varying the shift alone always misses these solutions. A different ordering can change the answer. We do not claim that seven is minimal or that other deterministic methods fail.

### 1. Check the eight witnesses by hand

~~~text
    0123456
0   .R..BB.
1   BRR....
2   B..B.B.
3   BB.R...
4   ..BBRBR
5   B....BB
6   ..BRRRR
~~~

Take $r=1$. Use rows $(0,2,4,5,6)$ and columns $(2,3,4,5,6)$ for block $A$, and the remaining rows $(1,3)$ and columns $(0,1)$ for block $B$. A matching that leaves $B$ must use a red edge. If row 1 goes to column 2, row 6 loses its only blue choice. If row 3 goes to column 3, row 1 must take column 0 to avoid a second red edge, leaving column 1 without a blue choice. Thus a target matching stays inside the two blocks.

In the next table a string specifies **local** column indices in $A$ in the displayed row order. A plus or minus is the permutation sign. The block $B$ has just one permutation of each red count 0 and 1.

| Red count in $A$ | Negative | Positive |
| --- | --- | --- |
| 0 | 21340 | 23140 |
| 1 | 21034, 23041, 31042 | 21043, 21430, 31240 |

For example, a full witness is $(4,0,3,1,2,5,6)$. Put $z_i=t+i$. Factor $z_i^2$ out of each row of $A$. For the resulting matrix let $D_j$ be its determinant coefficient at $x^j$. Summing the signed products $\prod_i z_i^{p_i}$ from the table gives

$$C=-4t^2(t+2)(t+4)(t+5)^4,\qquad D_0=Cz_3,\qquad D_1=Cz_1.$$

The determinant of $B$ is $z_3-xz_1$. Apart from the common row factors and the fixed reordering sign, the coefficient of interest is

$$D_1z_3-D_0z_1=C(z_1z_3-z_3z_1)=0.$$

For $s=1,\ldots,7$ the minimum neighborhood sizes of $s$ rows are $3,4,5,6,7,7,7$. These seven minima can be checked on the 127 nonempty subsets. The columns give the same list. In particular the graph satisfies the strengthened Hall condition $|N(S)|\ge\min(7,|S|+2)$ for every nonempty $S$ on either side.

### 2. Vary both the size and the target

Add $p=n-7$ rows and columns at the end. Join the new rows to all new columns and to columns 0 and 2 in blue. Join rows 0 and 3 to all new columns in red. Leave the other new entries absent. A matching that crosses between the old and new vertices must spend a red edge from an old row. With a budget of one, rows 1 and 6 must then take columns 0 and 2 in blue. This leaves no old column for a new row. Hence every target matching splits as one of the eight witnesses and an arbitrary permutation on the new vertices. In the determinant, the new block multiplies zero by a common factor.

A set containing a new row sees all $p$ new columns, plus at least two old columns, and retains the old bound for its old rows. A set of old rows alone has enough old neighbors up to size five. At size six or seven it contains row 0 or 3 and sees every column. This proves the strengthened Hall bound. The transposed argument uses columns 0 and 2 and the two incoming rows 0 and 3.

Let $m=\min(r,n-r)$. Recolor all present edges of the first $m-1$ rows of the list $(2,5,7,8,\ldots,n-1)$ red. Each such row was entirely blue on its support. There are enough rows since $m-1\le n-5$. This adds $m-1$ to **every** matching count, preserving exactly the same target permutations. If $m\ne r$, interchange red and blue everywhere. This sends each count $k$ to $n-k$ and keeps every signed weight at the corresponding degree. The conclusion follows.

### 3. Even a growing Hall bound is insufficient

For $n\ge11$ an alternative has $|N(S)|\ge\min(n,|S|+d)$ for every nonempty $S$, with $d=\lfloor(n-1)/4\rfloor$. Set $u=\max(5,d)$ and $w=n-u-d$. Then $w\ge\max(d,\lfloor n/2\rfloor-1)$, by substitution for $11\le n\le20$ and $u=d$ thereafter.

Keep only the two internal blocks of Section 1. Pad $A$ to size $u$ and $B$ to size $d$ with isolated blue diagonal pairs inside each block. Append a complete block $W$ of size $w$ with its first $m-1$ rows red and its remaining rows blue. Add all cross edges in the directed order $A\to B\to W\to A$, all red, and no other edges. The [generator](affine_family.py) preserves the original seven indices.

All three crossing counts must agree. A crossing costs at least two reds in addition to the mandatory $m-1$ from $W$. At target $m$ only internal permutations remain, so the same cancellation gives $8w!$ witnesses. Complement colors if needed. For the Hall bound, the internal perfect matchings supply $|S|$ neighbors. If $S$ misses any block, some occupied block has an unoccupied successor, which adds at least $d$ neighbors. If it meets every block, it sees every column. Reverse the cycle for the column bound.

### 4. Reproduce the computation

Run from this directory with Python 3.10+ and the standard library. The first command compares both implementations, including the [earlier eleven-row example](affine-slice.md). The optional grid checks 90 inputs of Section 2 and 60 of Section 3. The last command prints a new instance.

~~~sh
python3 verify_interpolation.py
python3 interpolate.py seven.json
python3 -m unittest test_interpolate
python3 verify_interpolation.py --grid
python3 affine_family.py 13 6 --expanded
~~~

The [permutation method](verify_affine.py) expands all signed products. The [interpolation method](interpolate.py) counts via subsets, uses fraction-free elimination on integer matrices, and recovers both variables by forward differences. The degrees are at most $n$ in $x$ and $\binom n2$ in $t$, since every column is used once. In each variable the samples run from zero through its degree bound. Equality of all coefficients is an exact check. A signed subset recurrence also checks $t=1$. Counting by subsets takes exponential time.

| Input | $r$ | Target matchings | Zero coefficients before swapping | Value at $t=1$ after swapping |
| --- | --- | --- | --- | --- |
| [Seven](seven.json) | 1 | 8 | 22 of 22 | −4345502515200 |
| [Eight](eight.json) | 1 | 12 | 29 of 29 | −4260632459734941696 |
| [Eleven](affine-slice.md) | 2 | 192 | 56 of 56 | −7110609957376506273766725962956800000000000 |

The eight-row input is a separate example. The control swaps the first two **input rows** and assigns weights using the new indices. The number of witnesses stays fixed. The same project agent prepared both implementations with access to the earlier result. This is an internal cross-check. Independent review remains open.

---

## 中文

> **研究草稿 · 待独立复核**　选题来自[许超（Chao Xu）的 Open Problems 第 1 题](https://chaoxu.prof/pages/open-problems.html)。这里检验 [Du 第三版定理 1.2](https://arxiv.org/pdf/2604.01571v3#page=3) 的具体赋权。原文已经[撤回](https://arxiv.org/abs/2604.01571v4)。本文不主张优先权。

**命题。** 对每个 $n\ge7$ 和每个 $1\le r<n$，都存在一张两侧各有 $n$ 个点、满足加强 Hall 条件的带编号二分图，恰有 **$8(n-7)!$ 个**完美匹配使用 $r$ 条红边，但

$$[x^r]\det M(x,t)\equiv0.$$

行列从 0 编号。缺边位置填零，蓝边填 $(t+i)^j$，红边填 $x(t+i)^j$。只改变平移参数 $t$ 会一直漏掉这些解。换序可能打破相消。这里没有证明七阶最小，一般的确定性精确匹配问题也仍然开放。

### 1. 手算七行

~~~text
    0123456
0   .R..BB.
1   BRR....
2   B..B.B.
3   BB.R...
4   ..BBRBR
5   B....BB
6   ..BRRRR
~~~

先取 $r=1$。把行 $(0,2,4,5,6)$、列 $(2,3,4,5,6)$ 分给 $A$ 块，行 $(1,3)$、列 $(0,1)$ 分给 $B$ 块。如果匹配跨块，必有一条红边从 $B$ 出去。若行 1 占列 2，行 6 失去唯一的蓝边。若行 3 占列 3，行 1 必须占列 0 才能避免第二条红边，列 1 就没有可用蓝边。因此目标匹配全在块内。

下表按上述行序写出 $A$ 的**块内列号**，符号取排列符号。$B$ 用零条或一条红边各有一种排法。

| $A$ 中红边数 | 负号 | 正号 |
| --- | --- | --- |
| 0 | 21340 | 23140 |
| 1 | 21034、23041、31042 | 21043、21430、31240 |

例如，完整的见证排列为 $(4,0,3,1,2,5,6)$。记 $z_i=t+i$。从 $A$ 的每行提出 $z_i^2$，剩下的行列式中 $x^j$ 的系数记作 $D_j$。把表中每一行的 $\prod_i z_i^{p_i}$ 按符号加起来，得到

$$C=-4t^2(t+2)(t+4)(t+5)^4,\qquad D_0=Cz_3,\qquad D_1=Cz_1.$$

$B$ 的行列式为 $z_3-xz_1$。去掉公共行因子和换序带来的整体符号，目标系数为

$$D_1z_3-D_0z_1=C(z_1z_3-z_3z_1)=0.$$

对大小从 1 到 7 的行集，最小邻域大小依次为 $3,4,5,6,7,7,7$。遍历 127 个非空子集即可核验。列侧相同。因此任一侧的非空集合 $S$ 都满足 $|N(S)|\ge\min(7,|S|+2)$。

### 2. 任意规模和目标

末尾补 $p=n-7$ 行和列。每个新行用蓝边连到全部新列以及旧列 0、2。旧行 0、3 用红边连到每个新列。其余新位置留空。如果匹配跨过新旧两块，必有一个旧行用掉唯一的红边。行 1 和 6 就必须分别用蓝边占据列 0 和 2，新行无法匹配到任何旧列。故目标匹配正好由八个旧解之一和新块的任意一个排列组成。新块的行列式只给零系数乘上公共因子。

行集只要含新行，就看见全部 $p$ 个新列、至少两个旧列，并保留旧行在旧块内的邻域。只含旧行时，至多五行已有足够多的旧邻点，六行或七行必含行 0 或 3，能看见全部列。列侧对称，旧列 0、2 和旧行 0、3 交换角色。

取 $m=\min(r,n-r)$。把列表 $(2,5,7,8,\ldots,n-1)$ 的前 $m-1$ 行中所有已有的边变成红色。它们原来全是蓝边，且 $m-1\le n-5$，所以行数足够。每个匹配的红边数同时增加 $m-1$，对应的目标排列不变。若 $m\ne r$，再把全图红蓝互换。计数从 $k$ 变为 $n-k$，对应项的带符号权重不变。

### 3. 邻域比行集多出线性数量也会失败

当 $n\ge11$ 时，另一种构造可保证任意非空集合 $S$ 满足 $|N(S)|\ge\min(n,|S|+d)$，其中 $d=\lfloor(n-1)/4\rfloor$。设 $u=\max(5,d)$，$w=n-u-d$。有 $w\ge\max(d,\lfloor n/2\rfloor-1)$，在 $11\le n\le20$ 时直接代入，此后用 $u=d$ 即得。

仅保留第 1 节的两个块内矩阵。分别把 $A,B$ 补到 $u,d$ 行和列，块内只为新增的每对行列加一条蓝色对角边。再加一个 $w$ 阶完全块 $W$，前 $m-1$ 行全红，其余全蓝。只沿 $A\to B\to W\to A$ 这三个方向加满红色跨块边。[生成器](affine_family.py)保留前七个行列号。

三个方向所用的跨块边数相等。只要跨块，除 $W$ 中必用的 $m-1$ 条红边外，至少还要从 $A,B$ 各用一条红边。因此目标为 $m$ 时恰有 $8w!$ 个解，仍按前面的公式相消。需要时交换颜色。每块各有内部完美匹配，已给 $S$ 提供 $|S|$ 个邻点。若有块没被占用，必有一个被占用块的后继没被占用，能多给至少 $d$ 个邻点。若每块都被占用，则邻域是全部列。列侧把环反向即可。

### 4. 自己复算

在本目录使用 Python 3.10+，只需标准库。第一条命令逐个对照两种实现，包括[原来的十一行例子](affine-slice.md)。第四条可选，检查第 2 节的 90 组输入和第 3 节的 60 组输入。最后一条生成新输入。

~~~sh
python3 verify_interpolation.py
python3 interpolate.py seven.json
python3 -m unittest test_interpolate
python3 verify_interpolation.py --grid
python3 affine_family.py 13 6 --expanded
~~~

[排列法](verify_affine.py)直接展开带符号的整数多项式。[插值法](interpolate.py)用子集递推计数，对整数矩阵做无分数消元，再用前向差分依次恢复两个变量。每列恰用一次，所以 $x,t$ 的次数分别至多为 $n,\binom n2$。各变量从零取到次数上界，足以精确恢复全部系数。另用带符号的子集递推核对 $t=1$。其中子集计数需要指数时间。

| 输入 | $r$ | 目标匹配数 | 换行前为零的系数 | 换行后 $t=1$ 时的系数值 |
| --- | --- | --- | --- | --- |
| [七行](seven.json) | 1 | 8 | 22 / 22 | −4345502515200 |
| [八行](eight.json) | 1 | 12 | 29 / 29 | −4260632459734941696 |
| [十一行](affine-slice.md) | 2 | 192 | 56 / 56 | −7110609957376506273766725962956800000000000 |

八行输入是另一个单独构造。对照实验交换**输入的前两行**，按新行号重新赋权，解的数量不变。两份实现由同一个项目 agent 写成，已知先前结果。本次为项目内部交叉检查，仍待独立复核。

[Back to English](#english)
