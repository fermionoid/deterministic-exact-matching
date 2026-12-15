# 从带符号的奇集价得到可切分的点值

本引理允许任意交叉。一个点可同时为任意多个奇集的唯一穿边的内端。所用的局部总价不计这些内端，即使这些内端上的总价没有任何上界。

## 1. 定义和结论

在偶阶点集上固定完配 $A$。一组带编号的奇集 $S_i$ 各有恰一条 $A$ 穿边。称其内端 $a_i$ 为锚点。$B_i=S_i-\{a_i\}$ 是一些完整 $A$ 边之并。给点值 $p_v$ 和任意符号的数 $z_i$。写

\[
 \begin{aligned}
 h_v&=\sum_{i:v\in B_i}|z_i|,\qquad h=\max h_v,\\
 g_{uv}&=p_u+p_v+
  \sum_i z_i\big([uv\in\delta S_i]-[uv\ni a_i]\big),\\
 G(J)&=\sum_{e\in J}|g_e|,\qquad
 D(J)=\sum_i|z_i|\big(|J\cap\delta S_i|-1\big) .
 \end{aligned}
\]
$J$ 取完配。每个括号的绝对值为 $[uv\in\delta B_i]$，所以
$|g_{uv}-p_u-p_v|\le h_u+h_v$。令
\[
 \sigma_{ij}=2(|S_i\cap S_j|\bmod2)-1,\qquad
 q_i=p_{a_i}+\sum_{j:a_i\in B_j}\sigma_{ij}z_j.
\]
对 $C\ge0$ 用 $[q]_C=\max(-C,\min(q,C))$，定义
\[
 F_v=p_v^2+2\sum_{i:v\in B_i}z_i[q_i]_C
                -\sum_{i,j:v\in B_i\cap B_j}\sigma_{ij}z_i z_j.       \tag{1}
\]
双和有序，含对角。因此 $|F_v-p_v^2|\le2C h_v+h_v^2$。

**引理。** 给完配 $W$，令 $E=G(A)+G(W)+D(W)$。若 $T\ge0$ 且 $C\ge T+20(h+E)$，则
\[
 \sum_{uv\in W:\ |p_u|,|p_v|\le T}|F_u-F_v|\le 1000 C E.            \tag{2}
\]
估计包括 $E=0$。点值可以任意大，其它边不参与左边。下一节用一个不截断的代数等式，随后才限制到这些边。[第 225 轮独立核验](ultra_review_225.md)有未去锚点的等式及无锚点深度界。

## 2. 先把每项写成两个普通奇集

加倍索引，每个 $i$ 有正本 $S_i$ 和副本 $\{a_i\}$，系数分别 $z_i,-z_i$，所谓正本只指编号，$z_i$ 可负。以下用 $U,V$ 表示带编号的任一份，用 $t_U$ 记其系数。仍记 $\sigma_{UV}=2\rho_{UV}-1$，其中 $\rho_{UV}=|U\cap V|\bmod 2$。这样 $g_{uv}=p_u+p_v+\sum_U t_U[uv\in\delta U]$。置

\[
 Q_U=p(U)+\sum_V t_V\rho_{UV},\qquad
 \widehat F_v=p_v^2+2\sum_{U\ni v}t_U Q_U-
                         \sum_{U,V\ni v}\sigma_{UV} t_Ut_V.
\]

定向 $e=uv\in W$，记 $d_U=[u\in U]-[v\in U]$。对 $e\in\delta U$，内外端分别写成 $a,b$，令
\[
 L_{U,e}=2Q_U-p_a+p_b-\sum_V \sigma_{UV} t_V([a\in V]+[b\in V]).
\]
相减并用双和的对称性得到
\[
 \widehat F_u-\widehat F_v=(p_u-p_v)g_e+
                    \sum_{U:e\in\delta U} d_U t_U L_{U,e}.            \tag{3}
\]
若 $k_U=|W\cap\delta U|=1$，写 $I_U(W)=\sum_{f\in W[U]}g_f$，$m_{UV}=|W[U]\cap\delta V|$。把 $U$ 内边的两端点值加总，得到
\[
 Q_U=p_a+I_U(W)+\sum_V t_V(\rho_{UV}-m_{UV}),\qquad
 \rho_{UV}=([a\in V]+m_{UV})\bmod2 .
\]
代回 $L$，令 $f=[a\in V], f'=[b\in V]$，有
\[
 L_{U,e}=g_e+2I_U(W)+\sum_V t_V R_{UV},\qquad
 R_{UV}=2\big([f=f'](m_{UV}\bmod2)-m_{UV}\big).                      \tag{4}
\]
确实，代入后相应系数为 $2(\rho_{UV}-m_{UV})-\sigma_{UV}(f+f')-|f-f'|$，分 $f=f'=0$、$f=f'=1$ 和相异三种情形即得。$|R_{UV}|\le2m_{UV}$，而 $k_V=1$ 时 $R_{UV}=0$，因为若 $m_{UV}=1$，唯一穿边已在 $U$ 内，不可能再穿 $ab$。副本的 $L_{U,e}$ 恒为 $g_e$。

## 3. 消去锚点的重复计费

用 $A$ 代 $W$，全部 $k_U=1$。上式中 $\rho_{UV}-m_{UV}=\sigma_{UV}[a\in V]$。设
\[
 q_U^*=Q_U-I_U(A)=p_a+\sum_{V\ni a}t_V\sigma_{UV}.
\]
这里 $a$ 是 $A$ 的穿边内端。对正本 $S_i$，$q_U^*=q_i$。对副本 $\{a_i\}$，$q_U^*=p_{a_i}+\sum_{j:a_i\in B_j} z_j$。验证第一式时，$a_i=a_j$ 意味着两个集合相交为奇，正、副本项抵消。其余只需保留 $a_i\in B_j$ 的项。

在 $\widehat F$ 中将 $Q_U$ 换成 $q_U^*$，所得恰为 (1) 未截断的式子。为说明这次消去，写 $M_{ij}=[a_i\in B_j]$。若锚点不同，$\sigma_{ij}=2(M_{ij}\mathbin{\mathrm{xor}}M_{ji})-1$，因为 $B_i,B_j$ 的交是些整对。对固定 $v$，两个锚点均为 $v$ 的正副本双和相消。一个指标 $i$ 满足 $v\in B_i$，另一个 $j$ 满足 $a_j=v$ 时，$\sigma_{ij}-\sigma_{S_i,\{a_j\}}=-2M_{ij}$。所以带负号的双和中混合项共为
\[
 4\sum_{i:v\in B_i}\sum_{j:a_j=v} z_i z_j M_{ij}.
\]
一次项中锚点为 $v$ 的两份差恰为其相反数。剩下的就是两个下标均在 $B$ 中的项。这是公式 (1) 不需要对锚点限深的原因。

从 (3) 到 (1)，先扣去 $2\sum_{i:v\in S_i}z_i I_{S_i}(A)$，再加上
$2\sum_{i:v\in B_i}z_i([q_i]_C-q_i)$。第一项只在 $S_i$ 的边界上改变，第二项只在 $B_i$ 的边界上改变。以下按 $i$ 分开计。

## 4. 单穿项

只看 (2) 左侧的边。若 $k_{S_i}=1$ 且 $e$ 穿 $B_i$，其情形只有两种。若 $e$ 接 $a_i$，则 $|q_i|\le T+h$。否则 $e$ 是唯一的 $S_i$ 穿边。对任意点 $v$ 有
\[
 \left|\sum_{V\ni v}t_V\sigma_{S_i,V}\right|\le 3h .               \tag{5}
\]
因为 $v\in B_j$ 的贡献至多 $h$，$a_j=v$ 时的两份差非零只可能在 $a_i\in B_j$，总量至多 $2h$。在 $Q_{S_i}$ 的 $W$ 表达式中，$k_V=1$ 时 $\rho_{UV}-m_{UV}=\sigma_{UV}[a\in V]$。若 $k_V\ge3$，偏离这项的绝对值至多 $k_V+2\le3(k_V-1)$。由 (5) 及 $Q_{S_i}=q_i+I_{S_i}(A)$ 得
\[
 |q_i|\le T+G(W)+3h+3D(W)+G(A)\le C .
\]
所以此类项不受截断影响。

合并正副本在 (3)、(4) 中的 $g_e$ 项。相同边、相同方向时正好抵消，余下仅在穿 $B_i$ 的边出现，合计至多 $2h G(W)$。其余项只在正本唯一的穿边出现，绝对值总和至多
\[
 \sum_{i:k_{S_i}=1}2|z_i|\left(
 |I_{S_i}(A)|+|I_{S_i}(W)|+
            \sum_{j:k_{S_j}\ge3}|z_j|m_{S_i,S_j}\right).
\]
$A[S_i]$、$W[S_i]$ 的每条边至少有一端在 $B_i$，故各边被计的 $|z_i|$ 总和至多 $2h$。对最末项，先取 $j$ 的穿边，再对所有含它的 $S_i$ 求和。利用 $\sum_{j:k_{S_j}\ge3}|z_j|k_{S_j}\le 3D(W)/2$，上式至多 $4h(G(A)+G(W))+6hD(W)$。

## 5. 多穿项和截断

若 $k_{S_i}\ge3$，副本项直接按 $|z_i g_e|$ 计，只有一条边。正本的 (3) 在扣除第 3 节的 $I(A)$ 后，$L$ 中的 $Q$ 已换成 $q_i$，其余部分由 (5) 控制。对不接 $a_i$ 的正本穿边，截断改变量恰好把 $q_i$ 换成 $[q_i]_C$。对接 $a_i$ 的任一计入边，$|q_i|\le T+h\le C$，本无改变量。这也包括只穿 $B_i$ 而不穿 $S_i$ 的边。故全部正本穿边贡献至多
\[
 \sum_{i:k_{S_i}\ge3}|z_i| k_{S_i}(2C+2T+6h).
\]
副本合计至多 $D(W)G(W)/2$。最后 (3) 第一项至多 $2T G(W)$。以上各项之和小于等于 (2) 的宽松上界，证明完毕。
