# U05：交叉亏量控制假想违例倍数

**范围。** 经典证明，未 Lean。第 1–2 节适用于 $p>2$ 的任意 G04 全局极值 $\gamma>1$，不要求存在三条独立射线。第 3 节仅对 [U04](U04-three-column-curvature.md) 的三射线情形给出谱比上限。不是一般上界证明。

设 $s=p/2,\ \kappa=1/(s-1),\ t=1+\kappa$，沿用 [G04](G04-global-extremal-pencils.md) 及 U04 的归一化：
$$
S=\sum_jv_jv_j^T=\begin{pmatrix}u&w\\w&v\end{pmatrix},\quad
v_j=(a_j,b_j)^T,\quad \|S\|_s=1,\quad
A=Z=(Q/\gamma)^{1/\kappa},\quad B=H/\gamma=S^{1/\kappa}.
$$
$\|A\|_t=\|B\|_t=1$；$\gamma>1$ 保证 $S\succ0$ 且 $w>0$。记 $H_{12}=k$。对每个混合列记 $r_j=b_j/a_j$，$J_j$ 是 G04 的最优标量支撑阵，非对角元为 $f_j$。记 $P$ 为第一行投影（随矩阵取其所在空间），$\mathcal C(R)=\operatorname{tr}P R(I-P)R^\kappa$。

## 1. 单个归一形状的标量测试范数

对任意归一化边际 $P_1,P_2\succeq0,\ \|P_i\|_s=1$，选定使交叉迹最大且非负的收缩，得到 PSD 列 Gram
$$
\begin{pmatrix}P_1&M\\M^*&P_2\end{pmatrix}
=\binom{F_1}{F_2}\begin{pmatrix}F_1^*&F_2^*\end{pmatrix}.
$$
写 $A_{ij}$ 为 $A$ 的块，并令
$$
J=\begin{pmatrix}
\operatorname{tr}A_{11}P_1& \operatorname{tr}A_{12}M^*\\
\operatorname{tr}A_{21}M&\operatorname{tr}A_{22}P_2
\end{pmatrix}.
$$
它逐项实非负，也是 PSD：令 $E_i$ 为两行嵌入，则 $J_{ij}=\operatorname{tr}F_i^*E_i^* A E_jF_j$，即两个矩阵 $A^{1/2}E_iF_i$ 的 Hilbert–Schmidt Gram，亦可直接用迹 Cauchy–Schwarz。

有 $\|J\|_t\le1$。若 $J=0$ 即得；否则 $R=J^\kappa$ 仍逐项非负，因为二阶矩阵函数的非对角元乘以非负的一阶差商，重复谱值时矩阵是标量阵。任意二阶非负 PSD 阵 $R$ 都能分解成有限个非负列外积 $R=\sum_i x_i x_i^T$：若 $R_{11}>0$，取 $(\sqrt{R_{11}},R_{12}/\sqrt{R_{11}})^T$ 和 $(0,\sqrt{R_{22}-R_{12}^2/R_{11}})^T$；若 $R_{11}=0$，则 $R_{12}=0$，只需第二轴。

对这些列逐一取块列 $(x_{i1} F_1;x_{i2} F_2)$，其总 Gram 记为 $Q'$。两行左 Gram 各自成比例，故 [G01](G01-common-row-gram.md) 给出 $\|Q'\|_s\le\|R\|_s$，并且
$$
\|J\|_t^t=\operatorname{tr}JR=\operatorname{tr}A Q'
\le\|Q'\|_s\le\|J^\kappa\|_s=\|J\|_t^\kappa .
$$
这就给出所需范数界。这里用的是 G01 中已证的共同形状比较，而非尚未解决的一般上界。

## 2. 每列的严格亏量与总量

对任一混合接触列，$J_j$ 满足第 1 节的条件，且由 G04 有
$$
H-J_j=(f_j-k)
\begin{pmatrix}r_j&-1\\-1&1/r_j\end{pmatrix},\qquad f_j\ge k.
$$
Hölder 给出 $\operatorname{tr}J_j S\le1$。若取等，因 $S$ 的 Schatten $t$ 对偶单位球支撑点唯一，必有 $J_j=S^{s-1}=B$。但接触要求 $J_jv_j=Hv_j=\gamma Bv_j$，这与 $\gamma>1$、$B\succ0$ 矛盾。因此
$$
(f_j-k)(u r_j+v/r_j-2w)=\operatorname{tr}(H-J_j)S>\gamma-1.
\tag{1}
$$
各列交叉已按支撑阵优化。令 $\delta=\mathcal C(A)-\mathcal C(B)$，则
$$
\begin{aligned}
\delta
&=\gamma^{-1}\sum_{a_j b_j>0}a_j b_j(f_j-k)\\
&>(1-\gamma^{-1})\sum_{a_j b_j>0}
\frac{(a_j b_j)^2}{u b_j^2+v a_j^2-2w a_jb_j}\\
&\ge(1-\gamma^{-1})\frac{w^2}{2\det S}.
\end{aligned}\tag{2}
$$
分母是 $v_j^T\operatorname{adj}(S)v_j$，对非零列严格正。最后一步用 Cauchy–Schwarz：混合列的分子平方根之和为 $w$，分母之和不超过全列和 $\operatorname{tr}(\operatorname{adj}(S)S)=2\det S$。纯列在第一行无交叉贡献，只在最后一步允许放大分母。

## 3. 与三射线夹逼联合

若再有 $2<p<3$ 且各标量外积张成实对称二阶阵空间，令
$$
r=\lambda_{\min}(B)/\lambda_{\max}(B)\in(0,1),\qquad
G_\kappa(r)=\frac{aU(r)-V(r)}{b}-1,
$$
其中 $a,b,U,V$ 仅指 U04 第 4、5 节的函数和常数。U04 给出 $\delta<\mathcal C(B)G_\kappa(r)=B_{12}wG_\kappa(r)$。故
$$
1-\gamma^{-1}
<\frac{2\det S\, B_{12}}{w}G_\kappa(r)
=\frac{2 r^\kappa(1-r)}
{(1+r^{\kappa+1})(1-r^\kappa)}G_\kappa(r).
\tag{3}
$$
最后一步写 $\lambda=\lambda_{\max}(B)$，则 $S=B^\kappa$ 使 $\det S=\lambda^{2\kappa}r^\kappa$，$B_{12}/w=\lambda^{1-\kappa}(1-r)/(1-r^\kappa)$，且 $\lambda^{\kappa+1}(1+r^{\kappa+1})=1$。所以限制只依赖指数和标量谱比，不依赖行维数、谱基角度或具体列数。若右侧为 $E<1$，可写成 $\gamma<1/(1-E)$。注意 $\gamma$ 是 Gram 范数比，原矩阵的 Schatten $p$ 范数比是 $\sqrt\gamma$。此式允许严格大于一的比值，不构成三转二或原题证明。

