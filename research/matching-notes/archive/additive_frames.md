# 无穷小低秩变换给出图上逐边的外积等式

## 1. 输入

固定奇素数 $q$，工作于 $k(z)$，其中 $k=\overline{\mathbb F_q}$，$z_e$ 是每条物理边独立的变量。完配 $M$ 的每条边标号零，其余标号 $w_e$ 化到素域。令 $K$ 为 Tutte 交替矩阵，$\mathcal R=-K^{-1}$，
\[
        \delta=\sum_e w_e z_e\partial_{z_e},\qquad \delta^q=\delta .
\]
确实 $q$ 次迭代是导子，且与 $\delta$ 在各生成元上相同。

给 $m$ 个观察位置 $F\subseteq M$。令 $G=\mathcal R[*,F]$，$R=\mathcal R[F,F]$。以下 $e_i$ 指两个单位行组成的矩阵，$R_i$ 指对应两行 $G[i,*]$。取正整数 $r$，$c\ge 2^{q+2}(r+1)$，另设 $s,L$ 为正整数。假设

1. $m\ge\max(3L,s+L)$。对任意不交的两批各 $L$ 个位置，满足[差商排除式 (2)](skew_compact.md)，参数 $d=6c+4$。
2. 在任意至少 $s$ 个位置上没有逐位置非零二元列 $h_i$ 使 $[h_i^\top R[i,j]h_j]$ 的秩至多 $c$。只须排除在有理函数域的有限可分扩张中的见证。
3. $R[I,F-I]$ 满行秩，对 $|I|\le b$，下文给 $b$ 的大小要求。
4. 有条目在 $k(z)$ 上的逐位置迹零矩阵 $H=\operatorname{diag}H_i$，满足
\[
                 B=\delta R+H R+R H^\top,\qquad
                 \operatorname{rank} B\le r .                        \tag{1}
\]

给常数
\[
 \ell=s+L,\qquad h=\ell+8,\qquad
 d_*=qr+4\ell,\qquad d_1=(1+4h)d_*.
\]
本稿只需 $b\ge (d_*+1)h+\ell$。后面允许先定更大的 $b$ 再选 $m$。

## 2. 低秩迹零作用的支撑

对任意迹零块阵 $T=\operatorname{diag}T_i$，条目在 $k(z)$，若 $T R+ R T^\top$ 秩至多 $c$，则非零块少于 $\ell$ 个。事实上考察
\[
                T^2 R-R(T^\top)^2=
          T(T R+ R T^\top)-(T R+ R T^\top)T^\top .
\]
它的秩至多 $2c$。$T_i^2=-(\det T_i) I_2$，若两批各 $L$ 个指标的行列式跨批全部不同，则每位置任取一行，违反差商排除式。故除不足 $L$ 个外行列式相同。若无出现 $L$ 次的值，就按值整批累加至首次达到 $L$ 次，还有至少 $L$ 个可用，矛盾。

若共同值非零，可在同一至多二次可分扩张取共同非零特征值，每个位置各取左特征向量。左右限制就给出被假设 2 排除的压缩，乘数是非零的两倍特征值。若共同值为零，在非零幂零块上取 $u_i^\top T_i=h_i^\top\ne0$，则 $h_i^\top T_i=0$。用 $u_i^\top$ 作左限制，$h_j$ 作右限制，也得到同一压缩。故非零块数少于 $\ell$。

## 3. 对所有物理边取同一个商

在行空间上写
\[
          \nabla x=\delta x+xH^\top,\qquad
          \mathcal D Y=\delta Y+H Y+Y H^\top .
\]
$\nabla(fx)=(\delta f)x+f\nabla x$，$\mathcal D$ 是 $\nabla$ 对二阶张量的诱导作用。用 $x\wedge y=x^\top y-y^\top x$。算子 $\nabla^q-\nabla$ 在 $k(z)$ 上线性，记为 $x\mapsto xP^\top$，因位置分块而逐位置作用。对二重张量的 $q$ 次迭代混合项在特征 $q$ 消失，故 $\mathcal D^q-\mathcal D$ 对 $Y$ 为 $P Y+Y P^\top$。在单位置的两个单位行的外积上，$\mathcal D$ 为零，故 $\operatorname{tr}P_i=0$。由 (1)
\[
                 P R+R P^\top=\mathcal D^{q-1} B-B .
\]
每次 $\mathcal D$ 至多使秩翻倍，可对外积分解用乘积法则。因此由第 2 节 $P$ 的支撑少于 $\ell$ 个位置。

对物理边 $e=uv$，以点表示沿 $z_e$ 的偏导。有
\[
             \dot B=(\mathcal D+w_e)\dot R+\dot H R+R\dot H^\top,
   \qquad    \dot R=\pm G_u\wedge G_v .                               \tag{2}
\]
第一式用 $\partial_e\delta=\delta\partial_e+w_e\partial_e$，第二式用负逆微分。$\dot B$ 秩至多 $2r$，$(\mathcal D+w_e)\dot R$ 秩至多四，所以每个 $\dot H$ 的支撑少于 $\ell$ 个位置。各边的支撑可以不同。

令 $Q_i$ 为 $e_i,R_i$ 的四行所张空间。先将 $P$ 支撑中的位置退去，将它们的 $Q_i$ 及 $B$ 各行的 $\nabla^j$ 像（$0\le j<q$）一起张成商核 $C_0$。其维数至多 $d_*$。这里可只取 $B$ 的一组行基及其迭代，因为乘积法则。它是 $\nabla$ 不变空间，由 $\nabla^q x=\nabla x+xP^\top$ 及
\[
                 \nabla e_i=H_i^\top e_i,\qquad
                 \nabla R_i=B_i-H_i R_i                             \tag{3}
\]
即知。在商中 $\nabla^q=\nabla$。

若有至多 $h$ 个尚未退去的位置，其 $Q_i$ 的全部四行在当前商中相关，将这批位置退去并把相应 $Q_i$ 加入商核，按 (3) 仍然不变。至多操作 $d_*$ 次。否则前 $d_*+1$ 批的原行都独立，由假设 3 在这些位置的补集看出，而它们模 $C_0$ 时至少损失 $d_*+1$ 维。最后商核 $C$ 的维数至多 $d_1$，退去位置总数至多 $\ell+hd_*$。记 $V=k(z)^{2m}/C$。未退者称为活位置，在 $V$ 中每批至多 $h$ 个活位置的 $Q_i$ 都合成直和且每个四维。更一般地任意至多 $b$ 个活位置合起来的维数至少为位置数的四倍减 $d_1$，由原行独立直接得出。

## 4. 每条边只涉及很少几个位置

用 $g_v$ 表示 $G_v$ 在 $V$ 的像，单位行及 $R_i$ 取像后沿用原记号。对活位置 $i$ 写
\[
 U_i=e_i,\qquad V_i=J R_i,\qquad
 J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
\]
$U_i,V_i$ 各是两行，由 (3) 有 $\nabla U_i=H_i^\top U_i,\ \nabla V_i=H_i^\top V_i$。对非零二元列 $a$，令
\[
 S_i(a)=\langle a^\top U_i,a^\top V_i\rangle,\qquad
 \mathcal L_i=\langle(a^\top U_i)\wedge(a^\top V_i):a\ne0\rangle .
\]
$\mathcal L_i$ 是三维空间，它的元素正是两组行之间以对称二阶阵为系数的混合外积。秩为系数矩阵秩的两倍。若秩二，支撑平面必为一个 $S_i(a)$。这里的支撑指交替矩阵的行空间。在 $Q_i$ 中，非零向量至多属于一个这样的平面，因为用 $U_i,V_i$ 表示时任一非零系数列都规定了 $a$ 的方向。

在 (2) 中对两侧同时模掉 $C$。因 $C$ 包含 $B$ 的行空间，$\dot B$ 消失，理由是秩分解微分后每项仍有一侧在原空间。剩下
\[
     \Delta_{uv}=(\nabla g_u)\wedge g_v+g_u\wedge(\nabla g_v)
                           +w_e g_u\wedge g_v\ \in\sum_{i\in I_e}\mathcal L_i .
                                                                         \tag{4}
\]
这里 $I_e$ 可取 $\dot H$ 的活支撑，因 $\dot H_i$ 迹零，$\dot H_i J$ 对称，故 $e_i$ 两行和 $\dot H_i R_i$ 对应两行的外积和属于 $\mathcal L_i$。这些 $Q_i$ 独立。左侧秩至多四，因此只保留非零项后 $I_e$ 至多两个位置。若有两个，每处秩二。式 (4) 对所有物理边，包括基准匹配边，均成立。

还需一条有界性。若 $g_v\ne0$ 且 $\nabla g_v=a_v g_v$，则在将任意一批原变量乘上新参数 $t$ 的代入下，$a_v$ 在 $t=0$ 没有极点。事实上 $\delta$ 不降低 $t$ 阶，设 $f_0=1,\ f_{j+1}=\delta f_j+a_v f_j$，则 $f_q=a_v$。若 $a_v$ 是负阶，则每一步第二项严格占优，得到 $q$ 倍负阶，矛盾。这里始终保留全部独立原变量作为代入后的系数。
