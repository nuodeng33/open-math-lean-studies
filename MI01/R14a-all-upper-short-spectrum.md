# R14a：精确去掉半幂，对任意有限上界指数紧窗排除小谱比三射线

**定理。** 对每个 $Q_0\ge4$ 有 $\rho(Q_0)>0$。任取 $4\le q\le Q_0,\ p=2q/(q-1)$，固定任意有限两个输出维数，允许任意有限列数和相容列宽。若 [G04](G04-global-extremal-pencils.md) 的严格上界全局最坏点含三个独立的标量列外积，则
$$
 \frac{\lambda_{\min}(H)}{\lambda_{\max}(H)}\ge\rho(Q_0),\qquad
                     H=(C_p(T)C_p(T)^\top)^{1/(q-1)}.                \tag{1}
$$
结论不限制行角、块秩或谱重数。它排除该类最坏点的一个参数端，**不是**小谱比实际输入的直接比较。没有得到 $\rho$ 的有效数值，不声称 $Q_0\to\infty$ 一致；两射线与中间谱仍要另解。经典证明，未 Lean。这里也不依赖把半幂比较外推至 $q>8$。

## 1. 两个不同的角尺度

沿用 [R14](R14-upper-transverse-anchor.md) 开头的首谱归一化，写 $K=q-1,\ d=q/2,\ r=\lambda_{\min}(H)$，$w=v^2$ 为最大谱点的较小行权。严格最坏点保证 $0<r<1,\ w>0$，且 $A,H$ 满足 [R13](R13-long-row-short-spectrum.md) 的伸缩式 (1)。用同一行投影比较
$\Delta_j=\mathcal W_j(A)-\mathcal W_j(H)$。由 [U04](U04-three-column-curvature.md) 有
$$
               \Delta_1>0,\qquad \mathcal D_q(A)\le\mathcal D_q(H).
 \tag{2}
$$
R14 给出固定 $C_0=C_0(Q_0)$，使 $r$ 充分小时 $w<C_0^2 r^K$。以下设
$$
               0<w\le C r^K,\qquad C=C_0^2.                        \tag{3}
$$
这样把接缝交给小角论证，不把 $O(r^K)$ 改成 $o(r^K)$。**先固定 $C$ 再取 $r$ 小**。这一范围比 R13 的 $w\le r^d$ 窄，正好容许更小的变分极点。

## 2. 长行双切，消去半幂系数

本节取
$$
 a=3/2,\qquad b=q-3/2,\qquad
 \Lambda_0=K/q,\qquad \Lambda\in[\Lambda_0-1/10,\Lambda_0+1/10].
$$
使用 R13 (5)–(7) 的**定义和积分推导**而不用其参数限制 (3) 或结论 (4)。选长行，$D_j=1-w+wr^j,\ D=D_K,\ T_0=r^K,\ I_0=1+T_0-D$（本节的 $T_0$ 指标量）。令
$$
 B=(K/(a\Lambda))^{K/(K-1)},\qquad
 h=\frac{K(K-a)}{K-1},\quad L=B r^h,\quad
 J=T_0\frac{L-I_0}{D L-T_0},\qquad
 \eta=\frac{T_0(1-D)(D-T_0)}{(D L-T_0)^2}.
$$
此处 $K-h=K/(2(K-1))>1/2$，故 (3) 给出
$$
 \frac{I_0}L=O_C(r^{K-h}),\qquad
 0<J<T_0<L<1,\qquad J/T_0=1+o(1),\qquad
 \eta r^{1-a}=O_C(r^{2(K-h)-1/2})=o(1).
$$
即使 $w/r^K$ 任意快趋零，这些估计仍成立。于是 $c=LJ/T_0-1\in(-1,0)$，由 R13 §1 有对谱变量 $q$ 次齐次、对概率权凸的势 $V$，其长行谱分布求和不超过参考势，且参考变分为
$$
 f(x)=g_L(x)+\eta g_J(x),\qquad
 g_y(x)=x^K\frac{x-y^{1/K}}{x^K-y}.
$$
这在正实轴是光滑除差，重合点取连续值。$c$ 可趋 $-1$，但每个参数都在开区间内；这里没有使用积分对 $c$ 的一致微分。

解四元双切线性系统
$$
 F(x)=f(x)+D_0' x^d+B_0 x^q-\lambda(D_b x^a+D_a x^b)+E,
 \qquad F(r)=F'(r)=F(1)=F'(1)=0 .
 \tag{4}
$$
这里 $D_0'$ 仅为待定系数。由刚得的 $\eta r^{1-a}=o(1)$ 及 $r^{K-a}L^{1/K-1}=a\Lambda/K$，R13 §2 的两个极限仍是
$$
 f(x)=x+o(1),\qquad r^{-a} f(rz)=(a\Lambda/K) z^K+o(1),
$$
在正紧集上 $C^2$，低端另在含零有界集上一致。$d>a$、$b>a$ 一致，故以 $E/r^a$ 为未知量，低端值和导数先定它和 $\lambda$，高端矩阵行列式为 $q-d$；解一致存在、连续，且
$$
 D_0'=2(\Lambda-\Lambda_0)+o(1),\quad
 \lambda=\Lambda+o(1),\quad
 B_0=1-2/q+o(1),\quad
 E/r^a=\Lambda(1-a/K)+o(1).
$$
因此对每个固定 $(q,r,w)$，使 $\Lambda$ 在上述区间内变化，介值定理给出
$$
                   D_0'=0,\qquad \Lambda=\Lambda_0+o(1).
 \tag{5}
$$
这一步消去的是**实际**系数，不是仅在极限中消去。下文只用如此选中的一个伸缩。

此时 $F\ge0$ 在 $x\ge0$ 全轴成立。在高端正紧集上，极限为
$$
 x+\frac{q-2}{q}x^q-\frac{K}{q}(x^a+x^b).
$$
将 $x^a,x^b$ 分别按指数 $1,q$ 作凸插值上界，因 $a+b=q$，所得恰为所需不等式。对 $x>0$ 只在 $1$ 处取等，且二阶系数严格正（一项的凸插值余差二阶导为 $(a-1)(q-a)>0$，另一项同理）。低端 $r^{-a}F(rz)$ 的极限为
$\Lambda_0[(a/K)z^K-z^a+1-a/K]$，按算几平均只在 $z=1$ 取等，二阶系数严格正。由精确双切和局部 $C^2$ 收敛，两处直接覆盖，零端也已包含。若 $x\to0$ 且 $x/r\to\infty$，则
$$
 g_L(x)/x^a \ge K^{-1}
       \min\{x^{1-a},(a\Lambda/K)(x/r)^{K-a}\}\longrightarrow+\infty ,
$$
而若 $x\to\infty$，则 $B_0 x^q$ 占优。以上按收敛子列论证，对整个 $[4,Q_0]$ 与 (3) 一致；不需控制矩阵任一非零谱值的下界。

最后在 $P A^a P$ 的长行内谱基用 R13 §2 末的同次凸论证：$V+B_0 m_q-\lambda m_a m_b$ 在固定 $m_a=D_a$ 时凸，参考取零（沿两支撑点同比伸缩求导），变分加常数为非负的 $F$。恢复任意缩放，逐基向量求和，得 $0\le\lambda\Delta_a$，其中 $\lambda>0$。故
$$
                          \Delta_{3/2}\ge0 .                         \tag{6}
$$
该步骤没有调用 U63、U64 或 $\Delta_d$ 的符号。

## 3. 固定 $a=3/2$ 的七零双切

设 $L_q,W_a$ 为 [L19](L19-two-channel-support.md) 的两变量齐次核。对每个小 $r$，取 $\alpha,\beta$ 使
$$
              L_q(1,x)-\alpha W_1(1,x)-\beta W_a(1,x)
$$
在 $x=r$ 值和一阶导数同时为零。因为
$L_q(1,x)=K-2x+O(x^2)$，
$W_1(1,x)=1-x+O(x^K)$，
$W_a(1,x)=1-x^{3/2}+O(x^{q-3/2})$，且导数余项同样逐幂成立，所以线性系统极限非奇异。得
$$
 \alpha=2+o(1),\quad \beta=q-3+o(1),\quad
 2-\alpha=\tfrac32\beta\sqrt r+O(r),\quad
 K-\alpha-\beta=\tfrac12\beta r^{3/2}+O(r^2)>0 .
$$
此处 $q\ge4$，故一致有 $\alpha,\beta>0$。如 L19 (3)，取 $x=e^{-2v}$，将上式双切核乘 $2\sinh v$ 并除以 $2x^{q/2}$。因 $q-2a=q-3$，双曲正弦的降序频率和系数为
$$
 \begin{array}{c|ccccc}
 \text{频率} & q+1 & q-1 & q-2 & q-3 & q-4\\ \hline
 \text{系数} & K-\alpha-\beta & 2\alpha+\beta-q-1
               &\beta&-\alpha&-\beta .
 \end{array}
$$
$q=4$ 时删去末尾零频。正频号为 $+,-,+,-,-$（或删去最后一个负号），第二项即 $(\alpha-2)-(K-\alpha-\beta)<0$。含反射后共七次变号。由 [L17 §1](L17-skew-support.md) 的实指数和 Descartes 法，实根至多七个，按重数计。原点至少三重，$\pm(-\log r)/2$ 各至少二重，恰耗尽；首频正，故半轴全域下支撑成立。单零谱由 $K-\alpha-\beta>0$，双零由齐次性。按谱对求和，参考侧恰取等，得到
$$
 \mathcal D_q(A)-\mathcal D_q(H)\ge\alpha\Delta_1+\beta\Delta_{3/2}>0 ,
$$
与 (2) 冲突。拼入 R14 的强角段即证 (1)。

**依赖及范围。** 只需 R14、R13 的行势构造与归一论证（本文重新核其变化部分）、U04、L19 的展开恒等式及 L17 的实零计数。未用 R13a 或 U57 的单点上界结论。上界端 $q=4$ 亦可直接由已知单点排除；这里保留该端只为说明无指数退化。
