# U34：任意列数、两条二维输出行的极值实化

**命题。** 固定 $2<p<3$。在两行输出上限各为二、列数和列宽不受限的 [G04](G04-global-extremal-pencils.md) 非线性全局极值中，若 $\gamma>1$，则压缩各列至二宽后，可通过两行和各列各自的酉基变换使**所有块同时成为实矩阵**。特别地，若这一输出尺寸内存在任意复反例，就存在三个不同斜率、每格非零时均为可逆实二阶的反例。本篇为经典必要条件，未 Lean；不声称已排除这样的实三列表。

## 1. 公共规范

以 $Q=TT^*,\ S=CC^T,\ C=C_p(T),\ s=p/2,\ \kappa=1/(s-1)$，
$\|S\|_s=1,\ \gamma=\|Q\|_s$，定义
$$
 \Theta=\frac{Q^{1/\kappa}}{\gamma^s}
 =\begin{pmatrix} X&K\\ K^*&Y\end{pmatrix},\qquad
 M=\gamma^{-(\kappa+1)},\qquad Q=M^{-1}\Theta^\kappa .
$$
这里把 G04–G06 的支撑矩阵 $Z$ **再除**以 $\gamma$，相应地标量盖阵变成 $S^{s-1}$。由 [U03](U03-square-output-reduction.md)、[U01](U01-scalar-output-row.md)、[G06](G06-common-kernel.md) §1，严格极值必两行真实维数均为二，$X,Y\succ0$，$K$ 可逆，至少有一个混合列，$S\succ0$。各非零列宽可取二，所有非零格可逆。若有反例，G04 §1 可选外积线性无关的至多三列极值；[U33](U33-two-column-small-support.md) 排除了至多两列，所以这种最简实现必有三列，且斜率互异（含允许的纯轴）。

先以行酉变换使 $D=\det K>0$ 实。任意混合列记作 $(U;V)$。由 G06 §2，在当前的缩放下仍有
$$
 U=L^{-1}KV,\qquad L\succ0.
$$
故以列酉变换可同时使 $\det U,\det V>0$。纯列另行处理。

定义
$$
 J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad F^\sharp=J\overline F J^*.
$$
它保乘法、与共轭转置交换、平方为恒等；$F^\sharp F^*=\overline{\det F}\,I$。对 Hermitian 二阶阵就是伴随矩阵 $\operatorname{adj} F$，在这个实向量空间上是线性的。

## 2. 混合列的消元公式

给定混合列，第 $i$ 格的 Schatten 范数为 $c_i$，小大奇异值比为 $\rho_i$。记
$g_i=(S^{s-1}(c_1,c_2)^T)_i/c_i>0$，依 [U10](U10-resonance.md) (1) 定义
$$
 \ell_i=g_i\frac{1-\rho_i^p}{(1-\rho_i^2)(1+\rho_i^p)^{(p-2)/p}},
 \qquad \tau_i=g_i\frac{\rho_i(1-\rho_i^{p-2})}{(1-\rho_i^2)(1+\rho_i^p)^{(p-2)/p}}>0.
$$
重根按连续值。令 $A=\ell_1 I-X,\ B=\ell_2 I-Y,\ R_1=\det A-\tau_1^2,\ R_2=\det B-\tau_2^2$。则
$$
 AU-KV=\tau_1 U^\sharp,\qquad BV-K^*U=\tau_2 V^\sharp . \tag{1}
$$
事实上对非零格 $U$ 一阶变分给 $XU+KV=g_1 c_1^{2-p}(UU^*)^{s-1}U$，其依据是 $\operatorname{tr}(TT^*)^s-\gamma^s\operatorname{tr}S^s$ 在极值处取全局最大零值。右端在奇异基中直接算出为 $\ell_1U-\tau_1U^\sharp$（$\det U>0$）；另一格同理。这一步不需转置表也是极值。

由图关系和 (1)，
$$
 A=L+\tau_1(\det U)(UU^*)^{-1},\quad
 B=K^*L^{-1}K+\tau_2(\det V)(VV^*)^{-1}.
$$
后项去掉 $\tau_i$ 的正定矩阵行列式均为一，所以 $A,B\succ0,\ R_1,R_2>0$。再置
$$
 H_1=R_2A-KB^\sharp K^*,\qquad H_2=R_1B-K^*A^\sharp K.
$$
有同一正数 $h$ 满足
$$
 \begin{aligned}
 UU^*&=hH_1^\sharp,\qquad VV^*=hH_2^\sharp,\\
 UV^*&=h\bigl[A^\sharp K B^\sharp+(\tau_1\tau_2-D)K^\sharp\bigr],\\
 h&=\frac{\det U}{\tau_1R_2+\tau_2D}
 =\frac{\det V}{\tau_2R_1+\tau_1D}.
 \end{aligned} \tag{2}
$$
验证：将 (1) 第二式与其 $\sharp$ 式相消，
$R_2 V=B^\sharp K^*U+\tau_2(K^*)^\sharp U^\sharp$。代入第一式，
$H_1U=(\tau_1 R_2+\tau_2D)U^\sharp$。右乘 $U^{-1}$ 知 $H_1\succ0$ 且 $\det H_1=(\tau_1R_2+\tau_2D)^2$，即得第一格公式。把 $V$ 的消元式代回 $UV^*$ 时用
$(KB^\sharp K^*)^\sharp K B^\sharp=D(\det B)K^\sharp$，
得到交叉公式。交换两行并取共轭转置得到相同的交叉公式，因 $UV^*$ 可逆，两个比例 $h$ 必相等。顺带，展开 $\det H_1$ 并除以 $R_2$ 得
$$
 R_1R_2+D^2-\operatorname{tr}(A^\sharp K B^\sharp K^*)-2D\tau_1\tau_2=0. \tag{3}
$$

## 3. 与总 Gram 的三次插值比较

由四维 Hermitian 谱分解，
$Q=d_0I+d_1\Theta+d_2\Theta^2+d_3\Theta^3$
可取实系数，谱重复或含零均无妨。总交叉块为
$$
 Q_{12}=d_1K+d_2(XK+KY)+d_3(X^2K+XKY+KY^2+KK^*K),
$$
其中 $KK^*K=\operatorname{tr}(K^*K)K-DK^\sharp$。另一方面 $Q_{12}$ 就是 (2) 在全部混合列上的和；纯列无贡献。记
$$
 a=\sum h_j,\qquad b=\sum h_j\tau_{1j}\tau_{2j}>0,\qquad
 c=a-d_3,\qquad W=b-Dc ,
$$
均只对混合列求和。用两行各自的特殊酉变换使 $X=\operatorname{diag}(x_1,x_2),Y=\operatorname{diag}(y_1,y_2)$，仍有 $\det K=D$。由
$A^\sharp=X+(\ell_1-\operatorname{tr} X)I$ 和 $B^\sharp=Y+(\ell_2-\operatorname{tr} Y)I$，
分别在 $X,Y$ 上用 Cayley–Hamilton 消去平方，即得
$$
 \Pi(x_i,y_j)K_{ij}+W K^\sharp_{ij}=0,\qquad
 \Pi(x,y)=cxy+e x+f y+g,\qquad e,f,g\in\mathbb R . \tag{4}
$$
这里 $i,j=1,2$ 是矩阵坐标而非块列指标。若 $X,Y$ 各有两个不同谱值且 $K$ 各元均非零，$W=0$ 将迫 $\Pi$ 在四个矩形顶点全零。取混合差知 $c=0$，于是 $b=0$，矛盾。因此此时 $W\ne0$，且 $K_{ij}^\sharp/K_{ij}$ 全实。

## 4. 同时实化

仍在上述两阵对角基中。若 $X,Y$ 均非标量且 $K$ 四元全非零，(4) 蕴含 $K_{11}K_{22},K_{12}K_{21}$ 都为实数，故对角酉相位可使四元同时为实：先调第一行和第一列，最后一格由交比为实保证。若某元为零，至多三条非零边不含四环，同样能用行列相位逐条调实。若 $X$ 是标量，先在 $Y$ 特征基上由两个相位使 $K^*K$ 为实对称；再用第一行的酉自由度把 $K$ 化为 $(K^*K)^{1/2}$，不改变 $X$。$Y$ 标量时对称。必要时翻转一条实坐标，使实 $K$ 的行列式重新为正。

于是 $\Theta$ 实。此时重新对各个混合列选定行列式为正的列规范，(2) 说明每个混合列的三个 Gram 块均为实。亦可直接按 $V=(VV^*)^{1/2},\ U=(UV^*)V^{-1}$ 选实因子，这是一个列酉变换。纯上列的非零 Gram 在其范数固定时最大化与 $X$ 的迹配对，故由严格 Hölder 等号为 $X^\kappa$ 的正倍数，可取实平方根；纯下列同理。

证明结束。此处只是把受限输出尺寸的任意列数问题约到实三列表，尚未把实三列约回两列，也未证明三列比较。
