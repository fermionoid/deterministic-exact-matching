# 第 225 轮独立核验 · 交叉奇集与平方点值

**结论。** 题面不等式成立，常数 $100$ 可换成 $9$。允许任意交叉、任意正负号，也可以按索引重复同一个集合。$E(W)=0$ 时逐条 $W$ 边的两端 $F$ 值相同。没有除以 $E(W)$ 的步骤。另有单奇集反例表明，若只保留 $h+\max|p|$，去掉 $E(A)$，则任何固定常数都不够，即使 $E(W)$ 趋零也是如此。

## 1. 记号和待核的量

写 $\chi_S(v)=[v\in S]$，$\rho_{ST}=|S\cap T|\bmod 2$，$\sigma_{ST}=2\rho_{ST}-1$。沿用题面的

\[
 \begin{aligned}
 g_{uv}&=p_u+p_v+\sum_{S:uv\in\delta S}z_S,\\
 Q_S&=\sum_{v\in S}p_v+\sum_T z_T\rho_{ST},\\
 F_v&=p_v^2+2\sum_{S\ni v}z_S Q_S
       -\sum_{S,T\ni v}\sigma_{ST}z_Sz_T .
 \end{aligned}
\]

令 $P=\max_v|p_v|$，$h=\max_v\sum_{S\ni v}|z_S|$，$M=P+h+E(A)$。对本次考察的完配 $W$，令

\[
 k_S=|W\cap\delta S|,\qquad G=\sum_{e\in W}|g_e|,\qquad
 D=\sum_S |z_S|(k_S-1).
\]

所有 $k_S$ 都是正奇数，故 $E(W)=G+D$。称 $k_S=1$ 的索引为紧，其余为非紧。非紧必有 $k_S\ge3$，从而

\[
 \sum_{S\ {\rm 非紧}} |z_S|k_S\le \tfrac32D .                \tag{1}
\]

## 2. 逐边展开，有序双和的系数

任意定向一条 $e=uv\in W$，记 $d_S=\chi_S(u)-\chi_S(v)$。对穿越 $S$ 的边，把内端另记为 $a$，外端为 $b$，定义

\[
 C_{S,e}=2Q_S-p_a+p_b-\sum_T \sigma_{ST} z_T
                     \big(\chi_T(a)+\chi_T(b)\big).
\]

内外端取决于 $S$，不要求各个 $S$ 在同一侧。直接相减得

\[
 F_u-F_v=(p_u-p_v)g_e+\sum_{S:e\in\delta S}d_S z_S C_{S,e}.        \tag{2}
\]

这是因为双和矩阵 $\sigma_{ST}z_Sz_T$ 对称，两端双和之差恰为
$\sum_{S,T}\sigma_{ST}z_Sz_T d_S(\chi_T(u)+\chi_T(v))$。交叉项交换 $S,T$ 后抵消，连 $S=T$ 的项也正确。又 $d_S(p_a-p_b)=p_u-p_v$。这一步依赖题目的有序、含对角口径。

## 3. 一次穿越时的精确余项

对紧的 $S$，令 $e_S=ab$ 为其唯一穿边，$a\in S$。写

\[
 I_S=\sum_{xy\in W:\ x,y\in S}g_{xy},\qquad
 m_{ST}=|\{xy\in W\cap\delta T:x,y\in S\}| .
\]

在 $S$ 中除 $a$ 外的点恰由这些内部配边配满。于是

\[
 Q_S=p_a+I_S+\sum_T z_T(\rho_{ST}-m_{ST}),\qquad
 \rho_{ST}=(\chi_T(a)+m_{ST})\bmod 2.                            \tag{3}
\]

先对参考完配 $A$ 使用 (3)。它同时紧于所有集合，所以每个 $m_{ST}$ 为零或一，$\rho_{ST}-m_{ST}=\sigma_{ST}\chi_T(a)$。因此每个 $S$ 都满足

\[
 |Q_S|\le P+\sum_{e\in A}|g_e|+h=M.                            \tag{4}
\]

再回到 $W$，只要求 $S$ 紧，$T$ 可任意。对 $f=\chi_T(a), f'=\chi_T(b)$ 及 $m=m_{ST}$，代 (3) 入 (2) 的系数得

\[
 \begin{aligned}
 C_{S,e_S}&=g_{e_S}+2 I_S+\sum_T z_T R_{ST},\\
 R_{ST}&=2(\rho_{ST}-m)-\sigma_{ST}(f+f')-|f-f'|\\
       &=2\big([f=f'](m\bmod2)-m\big).                         \tag{5}
 \end{aligned}
\]

核对末等式时，$f\ne f'$ 则 $2\rho_{ST}-\sigma_{ST}-1=0$；二者都为零时 $\rho_{ST}=m\bmod2$；二者都为一时 $1-\rho_{ST}=m\bmod2$。因此 $|R_{ST}|\le2m_{ST}$。若 $T$ 也紧，则 $m=0$ 或 $m=1$。后一情形唯一的 $T$ 穿边已整个落在 $S$ 内，必有 $f=f'$。故两种情形都给出 $R_{ST}=0$。这包括 $S=T$ 和交叉奇集。

## 4. 对所有匹配边求和

(2) 的首项合计至多 $2PG$。

**紧的 $S$。** (5) 中的前两项按 $W$ 边收账。每条边对固定 $S$ 的系数，穿越为一、内部为二、外部为零，正好是两端在 $S$ 中的个数。因此

\[
 \sum_{S\ {\rm 紧}}|z_S|\big(|g_{e_S}|+2|I_S|\big)
 \le\sum_{uv\in W}|g_{uv}|
       \sum_{S\ {\rm 紧}}|z_S|(\chi_S(u)+\chi_S(v))
 \le2hG .
\]

剩下的误差只来自非紧 $T$。固定 $T$ 后，每条 $T$ 穿边若被 $m_{ST}$ 计入，两个端点都属于 $S$。任选其中一端来界定求和便有 $\sum_{S\ {\rm 紧}} |z_S|m_{ST}\le h k_T$。故

\[
 \sum_{S\ {\rm 紧},T}|z_S z_T R_{ST}|
 \le 2h\sum_{T\ {\rm 非紧}}|z_T|k_T\le 3hD .                  \tag{6}
\]

特别不能把每个余项先粗估成同一个全局 $D$ 再乘全族的 $\sum |z_S|$，那样会丢掉端点上的 $h$ 界。

**非紧的 $S$。** 由 (4) 逐穿边有 $|C_{S,e}|\le2M+2P+2h\le4M$。因此 (1) 给出的合计上界是 $6MD$。

全部相加，

\[
 \boxed{\displaystyle
 \sum_{uv\in W}|F_u-F_v|
 \le 2(P+h)G+(6M+3h)D
 \le 9M E(W).}
\]

此处仅对完配使用奇偶性。若 $E(W)=0$，则所有非零系数对应的集合都紧且每条 $W$ 边 $g_e=0$，(2)–(5) 也逐边直接给出相等。

## 5. 小误差下，$E(A)$ 不能随意去掉

取奇数 $t\ge3$，两组各 $t$ 个点，第一组为唯一的奇集 $S$，$z_S=t^{-2}$。令 $S$ 内各点 $p=1$，外面各点 $p=-1-z_S$。$W$ 将两组一一对配，$A$ 只保留第一条对配，余下在两组内部各自配满。图只需 $A\cup W$，是简单图。设 $z=z_S$，则

\[
 \begin{aligned}
 h&=z,\quad P=1+z,\quad G=0,\quad E(W)=(t-1)z\longrightarrow0,\\
 E(A)&=(t-1)(2+z),\qquad Q_S=t+z,\\
 F_{\rm 内}&=1+2tz+z^2,\qquad F_{\rm 外}=(1+z)^2.
 \end{aligned}
\]

所以左侧为 $2t(t-1)z$，除以 $(h+P)E(W)$ 得 $2t/(1+2z)$，无界。这个例子并不违反原命题，因为 $E(A)$ 随 $t$ 增长。

即使完整保留 $E(A)$，通用常数也不能小于二。取两点一边，$W=A$，$S$ 为第一点，$p=(1,-1)$，$z>0$。左侧为 $2z+z^2$，分母为 $(1+2z)z$，比值随 $z\downarrow0$ 趋二。未求最优常数。

## 6. 独立整数复核

运行 [ultra_check_225_a.py](ultra_check_225_a.py)，使用 Python 3.11、不开 `-O`。程序直接以有序含对角双和算 $F$，核查 (4) 及最后两级上界；余项另作独立枚举。

* 六点上的 15 份 $W$，所有对 $W$ 紧的 $S$ 和任意奇集 $T$，共 11,520 个有序检查。$R_{ST}$ 取 $-4,-2,0$ 的次数分别为 720、1,440、9,360。两集皆紧时无非零值。
* 固定六点参考 $A$，任取两个不同的 $A$ 紧奇集，四种符号、每份 $W$、两种量级，共 33,120 组。10,560 组 $E(W)=0$。另有 16,560 组在共同除以 $10^{20}$ 后满足 $0<E(W)\le5\cdot10^{-20}$。这是整数等比例缩放，左右侧均为二次齐次，无浮点容差。
* 另测 1,200 组多索引混合符号输入，允许同集相反号，最多 16 点。第 5 节参数例测试 $t=3,11,101$，全部通过。

有限测试校验符号与数量；一般结论依赖逐边恒等式。
