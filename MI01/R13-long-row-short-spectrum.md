# R13：用长行的低极点排除上界小谱比三射线，第一版

**定理。** 取 $4<q\le9/2$，$p=2q/(q-1)$ 是**上界**指数。存在绝对常数 $\rho_0>0$，使 [G04](G04-global-extremal-pencils.md) 的任意固定输出上限、任意列数和列宽的严格全局最坏点若含三个线性无关的标量列外积，则
$$
 r=\lambda_{\min}(H)/\lambda_{\max}(H)\ge\rho_0,\qquad H=(C_p(T)C_p(T)^{\mathsf T})^{1/(q-1)}.
$$
这里 $r$ 是 [U64](U64-cubic-row-transfer.md) 的 $\rho$，不是其 $t=\rho^{q/3}$，也不是半幂后的谱比。只排这种极值，不是对给定小谱比输入的直接比较；无有效阈值，不与任何有限盒下限拼接。经典证明，未 Lean。另一稿 R13a 才处理更宽的指数范围。

## 1. 一个带参数的长行变分

令 $K=q-1,\ d=q/2$。采用 [U64 §4](U64-cubic-row-transfer.md) 的 $A,H$（$A=(TT^*/\gamma)^{1/K}$，$\gamma$ 为 Gram 范数比），两者同除以 $H$ 最大谱值。这里只需 $H$ 谱为 $1,r$，$0<r<1$，$P$ 取对应行坐标/行投影，$D_x=I+(\sqrt x-1)P$，且
$$
 \operatorname{tr}A^q=\operatorname{tr}H^q,\quad
 \operatorname{tr}(D_x A^K D_x)^{q/K}\le\operatorname{tr}(D_x H^K D_x)^{q/K}\quad(x>0).
 \tag{1}
$$
因此 $\operatorname{tr}P A^q=\operatorname{tr}P H^q$。记
$\mathcal W_a(B)=\operatorname{tr}P B^a(I-P)B^{q-a}$，
$\Delta_a=\mathcal W_a(A)-\mathcal W_a(H)$；换行不变。记 $w$ 为两行在 $1$ 谱点的**较小**权。假设
$$
          0<w\le r^d, 
 \tag{2}
$$
本节 $P$ 取长行，即其标量谱分布 $\nu_*=(1-w)\delta_1+w\delta_r$；令 $D_j=1-w+wr^j$。

**变分引理。** 本节允许 $4\le q\le6$，以及
$$
 0<u<1-1/K,\quad a=(q-u)/2,\quad b=(q+u)/2,\quad
 K/q<\Lambda<(q-2)^2/u^2 .
 \tag{3}
$$
参数在此域任意固定紧集内变化。则一致地，当 $r$ 充分小时，有
$$
 \Delta_a\ge\kappa\Delta_d,\qquad
 0<\kappa<1,\qquad
 \kappa=1-\frac{K}{q\Lambda}+o(1).
 \tag{4}
$$
$\kappa$ 可依赖 $q,u,\Lambda,r,w$，不依赖尺寸。

证明：沿用 [U57 §2](U57-paired-Schur-potentials.md) 的伸缩势，在 $P A^a P$ 的行内谱基取 $A$ 的谱分布 $\nu_i$。具体地，取 $s=q/K\in(1,2)$，$c\in(-1,0)$，设
$$
 k_\nu(v)=\int \frac{z^K}{v+z^K}\,d\nu(z),\qquad
 V(\nu)=\int_0^\infty v^{s-1}[c k_\nu(v)-\log(1+c k_\nu(v))]\,dv .
$$
则 $V$ 对概率权凸、对谱变量 $q$ 次齐次，且 $\sum_i V(\nu_i)\le V(\nu_*)$。这是将 (1) 的 $x=1+c$ 与 $x=1$ 处一阶项作差后在行空间用迹对数和对角 Jensen；[U57 §2](U57-paired-Schur-potentials.md) 只需 $1<s<2$，不要求此基对角化 $P A^{q/2}P$。奇异 $A$ 可在 $A^{K/2}(I+cP)A^{K/2}$ 的固定支撑上微分。

设 $T_0=r^K,\ D=D_K,\ I_0=1+T_0-D$，选
$$
 L=B r^h,\qquad
 B=\left(\frac{K}{a\Lambda}\right)^{K/(K-1)},\qquad
 h=\frac{K(K-a)}{K-1},\qquad
 J=T_0\frac{L-I_0}{D L-T_0}.
 \tag{5}
$$
由 (3)，$h<d<K$ 且各差一致离零。故 $I_0\le r^d+T_0=o(L)$，$T_0<L<1$，且
$$
 1-J/T_0=\frac{w(1-T_0)(1-L)}{D L-T_0}>0,\qquad J/T_0=1+o(1).
$$
特别 $0<J<T_0$；$1+c=LJ/T_0$ 的确在 $(0,1)$。值 $L,J$ 为 U57 秩一修改后的两特征值本身，不是它们的根；等式来自 $L+J=I_0+D\,LJ/T_0$。对每一固定参数允许将 $V$ 乘正常数，使其在 $\nu_*$ 的变分为
$$
 f(z)=g_L(z)+\eta g_J(z),\qquad
 g_y(z)=z^K\frac{z-y^{1/K}}{z^K-y},\qquad
 \eta=\frac{(1-J)(T_0-J)}{(1-L)(L-T_0)}
     =\frac{T_0(1-D)(D-T_0)}{(D L-T_0)^2}.
 \tag{6}
$$
确实 $k_{\nu_*}/(1+ck_{\nu_*})=(Dv+T_0)/((v+L)(v+J))$，两留数比为 $1:\eta$，对变分积分取 $s-1=1/K$ 即得。所有可去零点取连续值。这里
$\eta=O(r^{K+d-2h})=o(1)$ 且 $\eta r^{1-a}=o(1)$，因为 $1-a+K+d-2h=2(d-h)+u/2>0$。当 $w$ 任意快速趋零时不要求留数比下界。

## 2. 两个尺度上的双切

取实数 $A_0,B_0,\lambda,E$ 解
$$
 \Pi(z)=f(z)+A_0 z^d+B_0 z^q-\lambda(D_b z^a+D_a z^b)+E,\qquad
 \Pi(1)=\Pi'(1)=\Pi(r)=\Pi'(r)=0.
 \tag{7}
$$
对所有充分小的 $r$，解唯一且
$$
 \lambda=\Lambda+o(1),\quad A_0=2\Lambda-2+2/q+o(1),\quad
 B_0=1-2/q+o(1),\quad E/r^a=\Lambda(1-a/K)+o(1).
 \tag{8}
$$
为见此，$f(z)\to z$ 在正紧集上 $C^2$；又 $r^{-a}f(rz)\to (a\Lambda/K) z^K$，在有界非负区间一致，在正紧集上 $C^2$。第一极点在低端利用 $r^K/L=o(1)$ 以及 $r^{K-a}L^{1/K-1}=a\Lambda/K$；第二极点用 $J/T_0\to1$、$\eta r^{1-a}=o(1)$ 和 $g_{T_0 y}(rz)=r g_y(z)$。取未知量 $E/r^a$ 代 $E$，低节点方程用 $r^{-a}\Pi(rz)$ 在 $z=1$ 的值与导数。极限系统先由低端导数定 $\lambda$、低端值定 $E/r^a$，再由高端值及导数以行列式 $q-d>0$ 定 $A_0,B_0$，即 (8)。

证明 $\Pi\ge0$，并除两节点外严格。高端正紧集上极限为
$$
 z+(2\Lambda-2+2/q)z^d+(1-2/q)z^q-\Lambda(z^a+z^b).
$$
令 $z=e^{2v}$，除以 $z^d$，得
$$
 e^{-(q-2)v}-1+\frac{q-2}q(e^{qv}-1)-2\Lambda(\cosh(uv)-1)
 \ \ge\ 2[\cosh((q-2)v)-1-\Lambda(\cosh(uv)-1)] .
$$
这是因为 $(e^{xv}-1)/x$ 随 $x>0$ 非减。由双曲余弦级数、(3)，只在 $v=0$ 为零，且有严格正二阶项。低端 $r^{-a}\Pi(rz)$ 的极限为
$\Lambda[(a/K)z^K-z^a+1-a/K]$，按加权算几平均亦只在 $z=1$ 为零且二阶项严格正。这两个 $C^2$ 极限配合 (7) 精确双切，覆盖两节点邻域，低端的 $z=0$ 已包含。

为防止遗漏两尺度之间的空档，若原变量 $z\to0$ 而 $z/r\to\infty$，则
$$
 \frac{g_L(z)}{z^a}\ge \frac1K
 \min\{z^{1-a},\, (a\Lambda/K)(z/r)^{K-a}\}\longrightarrow+\infty ,
$$
由 $[z,L^{1/K}]x^K\le K\max(z,L^{1/K})^{K-1}$。这压过两个负幂项的绝对值（指带负系数的正幂项）；其余项非负。若 $z\to\infty$，$B_0 z^q$ 一致占优。以上若有反例，可在紧参数集取收敛子列并按 $z$、$z/r$ 的极限逐项排除；故小谱阈值对 (2) 的全部 $w$ 一致。

最后记 $m_j=\int z^j d\nu$，置
$$
 \mathcal E(\nu)=V(\nu)+\frac{A_0}{2D_d}m_d^2+B_0m_q-\lambda m_a m_b .
$$
这里 $V$ 已按 (6) 作正常数缩放。固定 $m_a=D_a$，$\mathcal E$ 对概率权凸；其在 $\nu_*$ 的变分加常数为 $\Pi$。沿同比伸缩求导得 $q\mathcal E(\nu_*)=\int z\Pi'(z)d\nu_*=0$，导数交换可在固定参数下依 U57 的积分两端估计直接验证（正支撑上 $k$ 的伸缩导数在零端 $O(v)$，无穷 $O(v^{-1})$）。故 $\mathcal E\ge0$，再按齐次性恢复任意分布，包括全零分布。在所取谱基
$$
 \sum_i m_a m_b=\operatorname{tr}P A^q-\mathcal W_a(A),\qquad
 \sum_i m_d^2\le\operatorname{tr}(P A^d P)^2
             =\operatorname{tr}P A^q-\mathcal W_d(A).
$$
两式在标量端均取等，且 $A_0>0$。遂 $0\le\sum_i\mathcal E(\nu_i)\le\lambda\Delta_a-A_0\Delta_d/(2D_d)$。置 $\kappa=A_0/(2D_d\lambda)$ 即证 (4)。本引理只用长行的一次变分，半幂项的对角 Jensen 方向由正系数保证，不需把两行变分选为同一伸缩参数。

## 3. 第一版的曲率收尾

现在取 $4\le q\le9/2,\ u=(q-1)/5,\ \Lambda=1$，满足 (3) 且
$$
 u^2>(q-2)(q-4)/3
$$
（两处分别化为 $q^2-7q+11<0$ 与 $3(q-1)^2>25(q-2)(q-4)$，在闭区间直接成立）。按 [L19](L19-two-channel-support.md) 的记号，$W_a(1,x)=(1-x^a)(1-x^b)$。这里 $u<1$ 且 $q>4$ 时不在 L19 的一般参数表内，须另证小谱双切。对小 $r$ 解
$$
 L_q(1,x)-\alpha W_1(1,x)-\beta W_a(1,x)
$$
在 $x=r$ 值和导数同时为零。因 $a>1$，当 $r\to0$ 矩阵极限非奇异，$\alpha\to2,\ \beta\to q-3$。由
$L_q(1,r)=K-2r+O(r^2)$、$W_1(1,r)=1-r+O(r^K)$、$W_a(1,r)=1-r^a+o(r^a)$（余项逐幂微分），得
$$
 2-\alpha=\beta a r^{a-1}+o(r^{a-1}),\quad
 K-\alpha-\beta=\beta(a-1)r^a+o(r^a)>0 .
$$
这里 $a\le1.9<2$，一致成立。零端和 $\alpha,\beta$ 均严格正。对角 $x=1$ 的二阶系数趋
$$
 q(q^2-1)/6-2(q-1)-(q-3)ab=(q-3)\left[u^2/4-(q-2)(q-4)/12\right]>0.
$$
如 L19 (3)，置 $x=e^{-2v}$，乘 $2\sinh v$ 并除以 $2x^{q/2}$。所得奇指数和的正频率按降序为
$q+1,q-1,u+1,q-3,1-u$，符号依次 $+,-,+,-,+$（第二项也可由 $2\alpha+\beta-q-1=(\alpha-2)-(K-\alpha-\beta)$ 读出）。频率严格分开；正负频率合计九次变号，故实零点至多九个，按重数计。零点 $v=0$ 至少三重、$\pm(-\log r)/2$ 各至少二重。因正半轴两端同为正，若出现额外零点或指定正根不止二重，正轴总重数至少四，奇性使总重数至少十一，矛盾。故双切在全轴给出 $L_q\ge\alpha W_1+\beta W_a$，零谱由连续性补入。

若严格三射线极值存在，按 [U04](U04-three-column-curvature.md) 有 $\Delta_1>0$、$\mathcal D_q(A)\le\mathcal D_q(H)$。由双切谱对求和得 $\Delta_a<0$。若 $w\le r^d$，这与 (4) 及 [U63](U63-cancelled-mass-half-power.md) 的 $\Delta_d\ge0$ 冲突；否则 $w>r^d/(1+r^d)$，[U64](U64-cubic-row-transfer.md) 与 L19 已排。由此得开头定理。$q=4$ 在核估计中只是闭端校验；原题的上界 $p=8/3$ 已见 U57。这里不使用也不推出下界端的 $p=8/5$ 结果。
