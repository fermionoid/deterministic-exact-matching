# A finite certificate in Lean · 偶数加权的 Lean 证明

[English](#english) · [中文](#中文) · [Lean](EvenCycle.lean) · [Runner](verify_lean.py) · [Paper, pp. 4–6](output/pdf/birkhoff.pdf) · [中文草稿](birkhoff.md)

## English

**Research draft awaiting independent review.** The checks cover the weighted-sum argument in the Birkhoff graph draft. The project grew out of [Problem 1 on Chao Xu’s page](https://chaoxu.prof/pages/open-problems.html). The original deterministic Exact Matching problem remains open.

The [Lean file](EvenCycle.lean) uses only Init. It proves a statement for every finite list, with a cutoff that can be chosen before seeing the list. This lets us finish the short proof without taking a diagonal subsequence. The conversion from the graph to the hypotheses of the certificate is still a paper argument.

### What the kernel checks

Let $F(0),\dots,F(r)$ be nonincreasing natural numbers, with $F$ extended arbitrarily beyond $r$. Write

$$U_{r,F}(\ell)=\sum_{i=0}^r(-1)^i\binom{\ell}{r-i}F(i),\qquad
\beta_\ell=\begin{cases}\ell\,2^{-\ell}&\ell\text{ even},\\0&\ell\text{ odd}.\end{cases}$$

* **weight_formula** proves convergence over the rationals of $\sum_{\ell<m}\beta_\ell\binom\ell j$ to $w_j=2j+1+(-1)^j(2j-1)/3^{j+2}$. The proof uses two Pascal recurrences and an elementary contraction estimate. The adjacent gap exceeds one.
* **weighted_limit** and **positive_tail** show that $\sum_{\ell<m}\beta_\ell U_{r,F}(\ell)$ tends to $\sum_{i=0}^r(-1)^i w_{r-i}F(i)$, strictly positive if $F(0)>0$. For the empty shape with one tableau the limit is $8/9$.
* **weighted_bounds** bounds the absolute value of every such partial sum by $(r+1)(r+2)F(0)$. **truncated_nonnegative** gives a sufficient condition on the truncated weights for the sign to hold.
* **finite_obstruction** says that for every $K$ there is an $N$ with the following property. For any $m\ge N$ and any finite list of triples $(r,F,q)$ as above with nonnegative rational masses $q$, if

$$\sum_{r>K}q(r+1)(r+2)F(0)\le\frac14,$$

then for at least one even $0\le\ell<m$ we have

$$1+\sum_{(r,F,q)}q\,U_{r,F}(\ell)>\frac14.$$

Here and above sums over triples count repeats. The term 1 is distinguished. Extra mass on the empty shape is allowed in the list. To see the mechanism, choose $m$ so that all weights through $K$ are within $1/4$ of their limits. Those terms are nonnegative after summation. The distinguished term alone contributes at least $8/9-1/4$, which leaves enough margin after the tail loss.

### How this applies on paper

Use the assumptions and notation leading to (7) on page 5. Fix $1<C<2$ in the density increment. For $r\le n/4$, use (2) with $2r$ pinned positions. The residual first row has no column in common with the lower shape, so, including any folding,

$$\sum_{\mu\vdash r} f^\mu X_{(n-r,\mu)}
\le 2C^{2r}/\binom{2r}r\le 2(2r+1)(C/2)^{2r}.$$

Choose $K$ so that the sum of this last bound times $(r+1)(r+2)$ for $r>K$ is at most $1/8$. Next choose $m\ge N(K)$ and keep it fixed as $n$ grows. Use the retained representatives with $\lambda_1+\lambda'_1-1\ge n-m$ and take $F(i)=f^{\mu/(1^i)}$, $q=X_\lambda$. Split off one unit at the trivial character. The masses are rational because the experiments defining the expectations have finite uniform inputs and the characters are integer valued.

For $r>n/4$ the proof of (7) with cutoff $m$ gives $O_m((r+1)(C/2)^{2r})$ for the aggregate mass times $F(0)$. Its polynomially weighted tail is below $1/8$ for large $n$. The order of choices matters. Only this second error is allowed to depend on $m$.

Now every retained shape has $\lambda_1>m$ for large $n$, so (5) gives its whole character on all the tested classes. Shapes failing the hook length condition contribute zero. The discarded long columns in the additive case give a uniform $o(1)$ by (4) and $p\ge C^{-n}$. Consequently (1) makes every tested equation at most $1/4$, contradicting the finite certificate. This proves the base below two by a finite reduction.

**Scope.** The character identities, the density argument, these tail estimates, the separate quantitative proof and the connection to matchings are outside this formalization. Type checking verifies the mathematical statements encoded in the file. Checking that the encoding matches the application remains a review task.

### Reproduce

Use Lean 4.37.0 on the executable path. From this directory run one of the following.

~~~sh
lean -DwarningAsError=true EvenCycle.lean
python3 -B verify_lean.py
python3 -B verify_lean.py --full
~~~

The script checks seven axiom reports. Its full mode additionally uses leanchecker, leanexport, leanchecker-paranoid, Lean4Lean and Nanoda from the toolchain. It writes a temporary proof export, checks it, and removes the build products. The replay uses the three standard axioms propext, Classical.choice and Quot.sound. No Mathlib checkout is needed. The checks run locally.

## 中文

**研究草稿，待独立复核。** 选题来自[许超（Chao Xu）的 Open Problems 第 1 题](https://chaoxu.prof/pages/open-problems.html)。这里形式化了 Birkhoff 图短证明中的加权求和，并把最后的极限论证改成一道有限判据。一般图上的 Deterministic Exact Matching 仍然开放。

### Lean 核过什么

取任意非增自然数列 $F(0),\dots,F(r)$，后面的值可随意补。记

$$U_{r,F}(\ell)=\sum_{i=0}^r(-1)^i\binom{\ell}{r-i}F(i),\qquad
\beta_\ell=\begin{cases}\ell\,2^{-\ell}&\ell\text{ 为偶数},\\0&\ell\text{ 为奇数}.\end{cases}$$

* **weight_formula** 从 Pascal 递推和收缩估计出发，在有理数上证明 $\sum_{\ell<m}\beta_\ell\binom\ell j$ 收敛到 $w_j=2j+1+(-1)^j(2j-1)/3^{j+2}$。相邻权重差大于 1。
* **weighted_limit** 和 **positive_tail** 证明 $\sum_{\ell<m}\beta_\ell U_{r,F}(\ell)$ 的极限是 $\sum_{i=0}^r(-1)^i w_{r-i}F(i)$，只要 $F(0)>0$ 就严格为正。空分拆只有一张空表，贡献为 $8/9$。
* **weighted_bounds** 证明任意部分和的绝对值都不超过 $(r+1)(r+2)F(0)$。**truncated_nonnegative** 给出了截短后仍保持非负的充分条件。
* **finite_obstruction** 证明对每个 $K$，先选好一个 $N$。此后任取 $m\ge N$ 和任意有限张三元组清单 $(r,F,q)$，允许重复，$q$ 为非负有理数。只要

$$\sum_{r>K}q(r+1)(r+2)F(0)\le\frac14,$$

就一定有某个偶数 $0\le\ell<m$ 满足

$$1+\sum_{(r,F,q)}q\,U_{r,F}(\ell)>\frac14.$$

单列的 1 来自平凡特征标，额外的空分拆质量可以留在清单中。关键在于先取 $m$ 让前 $K+1$ 个权重的误差都不超过 $1/4$，这些项加权后都非负。单列的 1 加权后至少贡献 $8/9-1/4$，扣完尾项还有余量。

### 怎样接回图论证明

沿用[短证明](birkhoff.md)中推导式 (7) 的假设和记号，取 $1<C<2$。当 $r\le n/4$ 时，固定 $2r$ 个位置。剩余首行与下面的分拆不共列。用式 (2)，计入转置合并，有

$$\sum_{\mu\vdash r} f^\mu X_{(n-r,\mu)}
\le 2C^{2r}/\binom{2r}r\le 2(2r+1)(C/2)^{2r}.$$

先选 $K$，让最后一项乘 $(r+1)(r+2)$ 后对 $r>K$ 求和不超过 $1/8$。再选 $m\ge N(K)$，让它在 $n$ 增大时保持不变。只取保留侧中 $\lambda_1+\lambda'_1-1\ge n-m$ 的分拆。置 $F(i)=f^{\mu/(1^i)}$，$q=X_\lambda$。平凡特征标的质量先取出 1。抽样来自有限均匀空间，特征标为整数，所以这些质量都是有理数。

对 $r>n/4$，沿用式 (7) 的证明，把截断位置取成 $m$，得到 $\sum_\mu qF(0)\le O_m((r+1)(C/2)^{2r})$。乘同一多项式再求和，充分大的 $n$ 下也不到 $1/8$。先选 $K$ 再选 $m$ 很重要，只有第二部分的常数可以依赖 $m$。

当 $n$ 足够大时，每个保留分拆的首行都长于 $m$，故式 (5) 给出所有所测循环的完整特征标。首钩长度不够的项恒为零。边标号情形中，省去长列的统一误差由式 (4) 和 $p\ge C^{-n}$ 控到 $o(1)$。于是式 (1) 让每个所测等式的左侧都至多为 $1/4$，与有限判据矛盾。这样基本界的最后一步可以免去共同子列的选取。

**形式化范围。** 表示论恒等式、密度递增、以上尾界、定量加强和匹配应用仍是纸面推导。复核时尤其值得检查这些条件是否准确对应 Lean 定理的假设。

### 复算

把 Lean 4.37.0 放在可执行路径上，在本目录任选下方一种检查。

~~~sh
lean -DwarningAsError=true EvenCycle.lean
python3 -B verify_lean.py
python3 -B verify_lean.py --full
~~~

[源文件](EvenCycle.lean)只引入 Init，无需 Mathlib。[脚本](verify_lean.py)检查七项公理报告。完整模式还调用工具链中的 leanchecker、leanexport、leanchecker-paranoid、Lean4Lean 和 Nanoda，对临时文件中的证明重新检查。只允许 propext、Classical.choice、Quot.sound 三项标准公理。检查在本地进行，结束后清理临时文件。
