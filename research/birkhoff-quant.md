# 两个循环尺度给出的定量加强

> **研究草稿 · 待独立复核**　[基本界与应用](birkhoff.md) · [英文稿](output/pdf/birkhoff.pdf) · [分拆验证](verify_birkhoff.py) · [级数验证](check_characters.py)

沿用[基本稿第 1 至 4 节](birkhoff.md)的记号，以下不使用第 5 节的密度递增或极限论证。动机来自[许超（Chao Xu）的 Deterministic Exact Matching](https://chaoxu.prof/pages/open-problems.html)。独立数部分针对 [Coregliano 和 Jeronimo 的猜想 1.6](https://arxiv.org/pdf/2007.05841#page=4)。一般图上的原问题仍然开放。

**定理。** 存在绝对常数 $\eta>0$，充分大的 $n$ 满足

$$\alpha(B_n)/n!\ \le 2^{-n}e^{-\eta\sqrt n}.$$

若阿贝尔群边标号使 $K_{n,n}$ 上长度为 4 的倍数的所有简单环交替和非零，则两个独立均匀完美匹配的标号和相同的概率也满足这一上界。

## 1. 两个尺度

以 $p$ 表示独立集的相对密度（A，取奇数 $n$），或标号和的碰撞概率（B，取偶数 $n$）。独立集为空时显然成立。按基本稿的抽样，置 $\Pi_\lambda=p f^\lambda X_\lambda$。这是分拆上的概率分布，$\Pi_{(n)}=p$。凡 $2\le c\le n$ 与 $n$ 同奇偶，都有

$$\mathbb E_\Pi\frac{\chi^\lambda((c))}{f^\lambda}=0.\tag{Q1}$$

A 中转置不改变这些量，故可合并到 $\lambda_1\ge\lambda'_1$ 一侧，合并后 $\Pi_{(n)}\ge p$。B 中由基本稿 (4) 知道 $\lambda'_1\ge n/8$ 的总质量为 $e^{-\Omega(n\log n)}$，下称例外集。A 中例外集为空。

记 $M=\max(\lambda_1,\lambda'_1)$。证明分两步。

* 取一个 $c\asymp\sqrt n$ 的循环，用 (Q1) 证明 $\Pi(M\ge n/3)\le e^{-\gamma\sqrt n}$，其中 $\gamma>0$ 为绝对常数。
* 取所有 $c\ge W$ 且与 $n$ 同奇偶的循环，$W=A n^{3/4}$，其中 $A$ 是后选的充分小的正常数。其加权特征标在平凡表示上至少为 $1/2$，负部期望至多 $2^{-n}e^{-\Omega_A(\sqrt n)}$。

下文的所有渐近估计都在所选常数固定后取 $n$ 充分大。其他奇偶性只需限制一行。独立集按该行的像分组，选相对密度最大的组。碰撞情形用平方范数的凸性，至少一个子阵的碰撞概率不小于原值。损失的常数可由略减 $\eta$ 吸收。

## 2. 分拆坐标和维数

设 $L=\lambda'_1$，$D$ 为对角格数，$D\le\sqrt n$。令

$$a_i=\lambda_i-i,\qquad b_i=\lambda'_i-i,\qquad \beta_i=b_i+1\quad(1\le i\le D).$$

各对角格上的臂、腿和格本身划分全图，所以 $\sum_i(a_i+\beta_i)=n$。令 $l_i=\lambda_i+L-i$。由 Jacobi–Trudi 在 $p_1=1$、其余幂和为零的代入，先将各行乘 $l_i!$，再取下降阶乘多项式的 Vandermonde 行列式，得

$$f^\lambda=n!\frac{\prod_{i<j}(l_i-l_j)}{\prod_i l_i!}.\tag{Q2}$$

在集合 $\{0,1,\dots,L-1\}$ 中去掉 $L-\beta_i$，加入 $L+a_i$，就得到 $\{l_i\}$。事实上 $L-\beta_j$ 不可能与任何 $l_i$ 相等，因为 $i\le\lambda'_j$ 时 $\lambda_i-i\ge j-i>-\beta_j$，而 $i>\lambda'_j$ 时 $\lambda_i-i\le j-1-i<-\beta_j$。再数元素即可。

写 $\Delta(a)=\prod_{i<j}(a_i-a_j)$。换一套坐标后，

$$f^\lambda=n!\frac{\Delta(a)\Delta(b)}
{\prod_i a_i!b_i!\prod_{i,j}(a_i+b_j+1)}.\tag{Q3}$$

为核对，空分拆的 (Q2) 去掉阶乘 $n!$ 后为 1。删去所有 $h_i=L-\beta_i$ 时，Vandermonde 绝对值除以阶乘积的比值乘上 $\Delta(b)/\prod_i b_i!$，因为每个 $h_i$ 与其余旧点的距离积为 $h_i!b_i!$，删去点之间的距离只应计一次。加入 $L+a_i$ 时，它到所有旧点的距离积为 $(L+a_i)!/a_i!$，从中除去到已删点的距离，再计新增点之间的距离便得 (Q3)。

## 3. 一个短循环的特征标

令 $m=\max(M,n/4)$。记 $(z)_c=z(z-1)\cdots(z-c+1)$，以下取无穷远 Laurent 展开的 $z^{-1}$ 项。令

$$T_\lambda(c)=(n)_c\,\frac{\chi^\lambda((c))}{f^\lambda}.$$

**引理。** 一致地对 $2\le c\le\sqrt n$，

$$T_\lambda(c)=\sum_{i=1}^D\big[a_i^c-(-\beta_i)^c\big]+O(c^2/n)\,m^c.\tag{Q4}$$

**系数公式。** 用基本稿第 4 节的逐行微分，把 $l_i$ 减去 $c$。由 (Q2)，重排后的维数比连同重排符号，乘 $(n)_c$ 后恰为

$$(l_i)_c\prod_{j\ne i}\frac{l_i-l_j-c}{l_i-l_j}.$$

负坐标和碰撞都给零。对 $i$ 求和，等价于取 $-1/c$ 倍的

$$[z^{-1}]\ (z)_c\prod_{i=1}^L\frac{z-l_i-c}{z-l_i},$$

因为各有限极点的留数之和正是这个系数。平移 $z\mapsto z+L$ 不变。空分拆的乘积与 $(z+L)_c$ 望远镜化为 $(z)_c$。使用第 2 节的换点公式，得到

$$T_\lambda(c)=-\frac1c[z^{-1}]\ (z)_c\prod_{i=1}^D(1-cR_i(z)),\qquad
R_i(z)=\frac{a_i+\beta_i}{(z-a_i)(z+\beta_i-c)}.\tag{Q5}$$

**误差。** 设 $s_i=a_i+\beta_i$。有 $R_i=O(z^{-2})$，对每个 $h\ge2$，

$$|[z^{-h}]R_i|\le 6s_i m^{h-2}.$$

若 $s_i\ge m/2$，两个极点距离至少 $m/3$，做部分分式即得。若 $s_i<m/2$，两个极点的模均至多 $m/2$，用 $(h-1)2^{2-h}\le 2$。这里 $n$ 充分大从而 $c\le m/6$。

在只取一个 $R_i$ 的项里，先把 $(z)_c$ 换为 $z^c$。由于系数 $|[z^{c-t}] (z)_c|\le(c^2/2)^t/t!$，误差总共至多

$$6nm^{c-1}(e^{c^2/(2m)}-1).$$

再把 $R_i$ 换为 $R_i^0=s_i/((z-a_i)(z+\beta_i))$。由 $R_i-R_i^0=cR_i/(z+\beta_i)$，误差至多 $6c(c-1)nm^{c-2}$。而 $[z^{-c-1}]R_i^0=a_i^c-(-\beta_i)^c$。

在取 $j\ge2$ 个 $R_i$ 的项里，把 $c+1-t$ 分成 $j$ 个至少为 2 的有序部分至多有 $\binom{c-j}{j-1}$ 种方法。故所有 $j$ 次项的绝对值之和至多

$$c^{j-1}\frac{(6n)^j}{j!}\binom{c-j}{j-1}m^{c+1-2j}e^{c^2/(2m)},$$

其中 $2j>c+1$ 时取零。除以 $m^c$ 后对 $j\ge2$ 求和，由 $n/m\le4$ 和 $c^2/m\le4$，上界为

$$e^2\sum_{j\ge2}\frac{24^j(c^2/m)^{j-1}}{j!(j-1)!}=O(c^2/n).$$

三项误差合起来即为 (Q4)。

## 4. 长行或长列的概率

取 $c=\delta\sqrt n+O(1)$ 与 $n$ 同奇偶，$\delta>0$ 固定且充分小。令 (Q4) 的误差至多 $m^c/8$。由 $\sum_i(a_i+\beta_i)=n$，所有形状都有 $|T_\lambda(c)|\le5m^c$。

在例外集外，若 $M\ge n/4$，则 $T_\lambda(c)\ge M^c/2$。A 中 $c$ 为奇数，主项各项非负，至少有一个幂的底数不小于 $M-1$。B 中 $c$ 为偶数，但所有 $\beta_i<n/8$，负项合计至多 $n(n/8)^{c-1}$，而 $a_1=M-1$。两种情况均用到 $(1-1/M)^c=1-o(1)$。

所以由 (Q1)，

$$\tfrac12(n/3)^c\Pi(M\ge n/3,\ \text{非例外})
\le 5(n/4)^c+5n^c e^{-\Omega(n\log n)}.$$

存在绝对常数 $\gamma>0$ 使

$$\Pi(M\ge n/3)\le e^{-\gamma\sqrt n}.\tag{Q6}$$

## 5. 长循环的第一行

现固定 $A>0$，取 $4A^2<\gamma/2$，置 $W=A n^{3/4}$。考虑

$$\Psi_\lambda=\sum_{\substack{2\le\ell\le n-W\\\ell\ {\rm even}}}\ell\,2^{-\ell}\chi^\lambda((n-\ell)).\tag{Q7}$$

有 $\Psi_{(n)}\ge1/2$，$|\Psi_\lambda|/f^\lambda\le 2$，例外集可整体略去，误差为 $e^{-\Omega(n\log n)}$。以下默认在例外集外。

记 $r=n-\lambda_1$，$\mu$ 是删去第一行所得的分拆。由基本稿 (5)，第一行的贡献为

$$\Psi_{\lambda,1}=\sum_{i=0}^r(-1)^i w^{*}_{r-i} f^{\mu/(1^i)},\qquad
w_j^*=\sum_{\substack{2\le\ell\le n-W\\ \ell\ {\rm even}}}\ell\,2^{-\ell}\binom\ell j.$$

**远离中点，$r\le n/2-W$。** 无限和 $w_j=2j+1+(-1)^j(2j-1)/3^{j+2}$ 的相邻差大于 1。对所有 $j\le r$，截去的尾和一致为 $o(1)$。确实，在 $n-W<\ell\le 2n$，由二项分布尾界，

$$2^{-\ell}\binom\ell j\le\exp(-(\ell-2j)^2/(2\ell))\le\exp(-W^2/(4n)).$$

在 $\ell>2n$ 时上界可取 $e^{-\ell/8}$。乘 $\ell$ 后分别求和即可。所以 $w^*_j$ 在需要的区间仍递增。表数 $f^{\mu/(1^i)}$ 随 $i$ 不增，故 $\Psi_{\lambda,1}\ge0$。

**中间区间，$|r-n/2|\le W$。** 用 $w^*_j\le w_j$ 得 $|\Psi_{\lambda,1}|\le O(n^2)f^\mu$。设 $h=\lambda_1=n-r\ge n/3$。由钩长公式，

$$\frac{f^\mu}{f^\lambda}
=\binom nr^{-1}\prod_{j=1}^h\left(1+\frac{\mu'_j}{h-j+1}\right)
\le \binom nr^{-1}\exp\left(\frac rh\sum_{j=1}^h\frac1j\right).$$

最后一步对两个反序数列用重排不等式，缺少的列长补零。

写 $H(t)=-t\log t-(1-t)\log(1-t)$，对数均为自然对数。由二项分布在其整数均值取得最大值，以及 $\log u\le u-1$，有

$$\binom nr\ge\frac{e^{nH(r/n)}}{n+1},\qquad
\log2-H(t)\le(2t-1)^2.$$

故此区间的 $|\Psi_{\lambda,1}|/f^\lambda$ 至多 $2^{-n}\exp(4W^2/n+O(\log n))$。整个区间包含在 $M\ge n/3$ 中，再乘 (Q6)，其负部期望至多 $2^{-n}e^{-\Omega(\sqrt n)}$。

## 6. 其余边条

考虑长度 $c=n-\ell\ge W$、剩余形状为 $\tau$ 的一次有效移除，起始行记 $i$。只需处理以下两种情形。

* $i\ge2$。
* $i=1$ 且 $\lambda_1<n/2-W$。

我们逐项证明

$$2^c\,f^\tau/f^\lambda\le e^{-\Omega_A(\sqrt n)}.\tag{Q8}$$

从坐标 $\lambda_i-i$ 减去 $c$，有三类移动。两端都非负时只改一条臂，两端都为负时只改一条腿。其余情形恰为一条臂和一条腿同时消失。后一描述来自第 2 节的缺点集合 $\{-\beta_j\}$。

### 6.1 一条臂或一条腿变短

设改变的臂为 $u=a_i$。由 (Q3)，

$$\frac{f^\tau}{f^\lambda}
=\frac{(u)_c}{(n)_c}\prod_{j\ne i}\frac{|u-c-a_j|}{|u-a_j|}
\prod_j\frac{u+b_j+1}{u-c+b_j+1}.\tag{Q9}$$

改变一条腿时交换 $a,b$。两种情况下都满足 $u\le n/2$。对臂，当 $i\ge2$ 时 $\lambda_i\le n/2$，第一行则由所处理情形保证。对腿，A 中 $\lambda'_1\le\lambda_1$ 且 $\lambda'_1+\lambda_1\le n+1$，所以 $b_1\le(n-1)/2$。B 中 $\lambda'_1<n/8$。

于是

$$2^c\frac{(u)_c}{(n)_c}
\le\prod_{t=0}^{c-1}\left(1-\frac{t}{n-t}\right)
\le e^{-c(c-1)/(2n)}.$$

若 $u\le n/4$，另有上界 $2^{-c}$。两个乘积共至多 $2\sqrt n$ 个因子，每个至多 $2n$。当 $u\le n/4$ 或 $c\ge n/10$ 时，这个粗界已足够，因为 $W\gg\sqrt n\log n$。

剩下 $u>n/4$ 且 $c<n/10$。与 $u$ 同类且长度至少 $n/8$ 的坐标至多 8 个，各付出因子 $2n$。其余同类坐标小于 $u-c$，相应的比值不超过 1。异类坐标给出的乘积至多 $(1+7c/n)^{\sqrt n}$。故修正项的对数至多 $O(\log n+c/\sqrt n)=o(c^2/n)$，得到 (Q8)。

### 6.2 一条臂和一条腿同时消失

设消失的臂和腿长为 $a,b$，则 $c=a+b+1$。由 (Q3) 删除这两个坐标，

$$\frac{f^\tau}{f^\lambda}=
\frac{c\,a!\,b!}{(n)_c}
\prod_{u\in\{a_i\}\setminus\{a\}}\frac{u+b+1}{|u-a|}
\prod_{v\in\{b_i\}\setminus\{b\}}\frac{a+v+1}{|v-b|}
\le\frac{(2n)^{2\sqrt n}}{\binom nc\binom{c-1}a}.$$

若 $c\le 2n/3$，由 $H(t)/t$ 递减且 $H(2/3)/(2/3)>\log2$，得 $\binom nc\ge 2^c e^{\Omega(c)}/(n+1)$，足够吸收分子。

若 $i\ge2$，边条不碰首行，所以 $c\le n-\lambda_1$。A 中另有 $c\le 2\lambda_1$，故 $c\le2n/3$。B 中若 $\lambda_1\ge n/3$ 则第一条界已足够，否则 $c\le\lambda_1+\lambda'_1-1<2n/3$。

最后，若 $c>2n/3$，必为 $i=1$ 且 $\lambda_1<n/2-W$，于是 $a,b\le n/2-W$。置 $s=n-c$，则 $2W-1\le s<n/3$ 且 $|a-b|\le s+1$。因此

$$\log\binom ns\ge s\log(n/s)\ge s\log 3,\qquad
\log\frac{2^c}{\binom{c-1}a}
\le O(\log n)+\frac{(s+1)^2}{c-1}
\le O(\log n)+(1/2+o(1))s.$$

因 $s\gg\sqrt n\log n$，仍有 (Q8)。

## 7. 结论

(Q7) 中每条剩余边条在除以 $f^\lambda$ 后的绝对贡献为 $\ell\,2^{-n}(2^c f^\tau/f^\lambda)$，长度和起始行至多各 $n$ 种，由 (Q8) 合计至多 $2^{-n}e^{-\Omega_A(\sqrt n)}$。加上第 5 节中间区间和例外集的误差，(Q1) 给出

$$0=\mathbb E_\Pi\,\Psi_\lambda/f^\lambda
\ge p/2-2^{-n}e^{-\Omega_A(\sqrt n)}.$$

这证明了定理。所有估计都只使用指定奇偶性的一类循环。[有限核验程序](verify_birkhoff.py)分别核对三种移除的维数比、第一行贡献及特征标正交性，[另一套程序](check_characters.py)用形式级数复核 (Q5)。这里的常数没有优化，有限样本不构成渐近证明。
