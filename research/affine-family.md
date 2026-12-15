# A seven-row cancellation for every interior target

[Input](seven.json) · [Run](verify_interpolation.py)

> **Research draft awaiting independent review.** The project starts from [Problem 1 on Chao Xu’s page](https://chaoxu.prof/pages/open-problems.html). We test the fixed weights of [Du, v3, Theorem 1.2](https://arxiv.org/pdf/2604.01571v3#page=3). The paper was [withdrawn](https://arxiv.org/abs/2604.01571v4). We make no priority claim.

**Claim.** For every $n\ge7$ and $1\le r<n$, there is an ordered bipartite brace on $n+n$ vertices with **exactly $8(n-7)!$ perfect matchings using $r$ red edges**, yet

$$[x^r]\det M(x,t)=0\quad\text{in }\mathbb Z[t].$$

Here $M_{ij}=(t+i)^j$ on a blue edge, $x(t+i)^j$ on a red edge, and zero otherwise. Indices start at 0. Thus varying the shift alone always misses these solutions. A different ordering can change the answer. We do not claim that seven is minimal or that other deterministic methods fail.

## 1. Check the eight witnesses by hand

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

## 2. Vary both the size and the target

Add $p=n-7$ rows and columns at the end. Join the new rows to all new columns and to columns 0 and 2 in blue. Join rows 0 and 3 to all new columns in red. Leave the other new entries absent. A matching that crosses between the old and new vertices must spend a red edge from an old row. With a budget of one, rows 1 and 6 must then take columns 0 and 2 in blue. This leaves no old column for a new row. Hence every target matching splits as one of the eight witnesses and an arbitrary permutation on the new vertices. In the determinant, the new block multiplies zero by a common factor.

A set containing a new row sees all $p$ new columns, plus at least two old columns, and retains the old bound for its old rows. A set of old rows alone has enough old neighbors up to size five. At size six or seven it contains row 0 or 3 and sees every column. This proves the strengthened Hall bound. The transposed argument uses columns 0 and 2 and the two incoming rows 0 and 3.

Let $m=\min(r,n-r)$. Recolor all present edges of the first $m-1$ rows of the list $(2,5,7,8,\ldots,n-1)$ red. Each such row was entirely blue on its support. There are enough rows since $m-1\le n-5$. This adds $m-1$ to **every** matching count, preserving exactly the same target permutations. If $m\ne r$, interchange red and blue everywhere. This sends each count $k$ to $n-k$ and keeps every signed weight at the corresponding degree. The conclusion follows.

## 3. Even a growing Hall bound is insufficient

For $n\ge11$ an alternative has $|N(S)|\ge\min(n,|S|+d)$ for every nonempty $S$, with $d=\lfloor(n-1)/4\rfloor$. Set $u=\max(5,d)$ and $w=n-u-d$. Then $w\ge\max(d,\lfloor n/2\rfloor-1)$, by substitution for $11\le n\le20$ and $u=d$ thereafter.

Keep only the two internal blocks of Section 1. Pad $A$ to size $u$ and $B$ to size $d$ with isolated blue diagonal pairs inside each block. Append a complete block $W$ of size $w$ with its first $m-1$ rows red and its remaining rows blue. Add all cross edges in the directed order $A\to B\to W\to A$, all red, and no other edges. The [generator](affine_family.py) preserves the original seven indices.

All three crossing counts must agree. A crossing costs at least two reds in addition to the mandatory $m-1$ from $W$. At target $m$ only internal permutations remain, so the same cancellation gives $8w!$ witnesses. Complement colors if needed. For the Hall bound, the internal perfect matchings supply $|S|$ neighbors. If $S$ misses any block, some occupied block has an unoccupied successor, which adds at least $d$ neighbors. If it meets every block, it sees every column. Reverse the cycle for the column bound.

## 4. Reproduce the computation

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
