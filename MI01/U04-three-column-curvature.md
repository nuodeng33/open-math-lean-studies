# U04：三列上界极值必须有跨越标量谱比的耦合，并满足双曲率夹逼

**范围。** $2<p<3$。沿用 [G04](G04-global-extremal-pencils.md)，假设固定输出上限上的全局极大值 $\gamma>1$。若其实现有三个线性无关的标量列外积，则以下约束同时成立。它排除单侧谱比的三列见证，不是三列归约到两列的完整证明。仅经典推导，未 Lean。对比 [Ma 的椭圆覆盖与两列归约](https://doi.org/10.5281/zenodo.24859135) §§5–6：邻近缩放仍由同三条射线支撑这一点已有相近机制；此处研究上界同一非线性极值的原、对偶两种缩放曲率。

## 1. 记号与结论

写 $s=p/2,\ \kappa=1/(s-1)>2,\ t=\kappa+1$，所以 $s=t/\kappa$。设
$$
A=Z=(Q/\gamma)^{1/\kappa},\qquad B=H/\gamma=S^{1/\kappa}.
$$
$\operatorname{tr}A^t=\operatorname{tr} B^t=1$。行投影 $P$ 按所在空间取第一行输出投影或标量第一轴投影。设 $r_0=\lambda_{\min}(B)/\lambda_{\max}(B)$。由 [G06](G06-common-kernel.md) 的非平凡性，$S\succ0$ 且有混合列，故 $0<r_0<1$，并且 $B_{12}>0$。若 $E_x,E_y$ 为 $A$ 的谱投影，称 $x>y\ge0$ 为一对耦合谱值，当且仅当 $\|E_x P E_y\|_2>0$，这里 $\|\cdot\|_2$ 是 Frobenius 范数。

**必要条件。** 若 $\{v_jv_j^T\}$ 张成实对称二阶阵空间，$A$ 必有一对耦合谱值使 $y/x<r_0$，也必有另一对耦合谱值使 $y/x>r_0$。另外，第 5 节给出总交叉量的显式上界。若选取 G04 至多三列实现，则不张成时本可用线性依赖消去冗余列。

## 2. 伸缩曲率与正交叉量

对于 $R\succeq0,\ a>1$，置 $D_z=\exp(zP/2)$，$g_a(R,z)=\operatorname{tr}(D_z R D_z)^a$，定义
$$
\begin{aligned}
L_a(x,y)&=a(x^a+y^a)-(x+y)\frac{x^a-y^a}{x-y},\\
\mathcal D_a(R)&=\sum_{x>y}\|E_x P E_y\|_2^2 L_a(x,y),
\end{aligned}
$$
这里谱投影随 $R$ 而定，重谱值不重复列入。直接微分给出
$$
g'_a(R,0)=a\operatorname{tr}P R^a,\qquad
g''_a(R,0)/a=a\operatorname{tr}P R^a-\mathcal D_a(R).
\tag{1}
$$
具体地，$g'_a(R,z)/a=\operatorname{tr}P(D_zRD_z)^a$，导数方向是 $(PR+RP)/2$。在谱基中第二次微分出现系数 $(x+y)(x^a-y^a)/(2(x-y))$，而 $P^2=P$ 使常规项 $a\operatorname{tr} P R^a$ 对应 $a(x^a+y^a)/2$，合并有序对即得。函数 $x\mapsto(x_+)^a$ 为 $C^1$，其矩阵函数在有限维的第一差商公式也适用于零谱。亦可只沿固定秩的伸缩轨道微分。

再置
$$
\mathcal C(R)=\operatorname{tr}P R(I-P)R^\kappa
=\sum_{x>y}\|E_x P E_y\|_2^2 (x-y)(x^\kappa-y^\kappa).
\tag{2}
$$
后一式用 $P^2=P$ 展开即可。**严格有**
$$
\mathcal C(A)>\mathcal C(B)>0.
\tag{3}
$$
事实上，记 $H_{12}=k$。G04 的每个混合接触列对应 $J_j$，其非对角元 $f_j$ 是归一交叉最优值。$H-J_j\succeq0$ 且 $(H-J_j)v_j=0$，从而 $f_j\ge k$。每列都实现其最优交叉，相应迹积为实非负数；纯列无交叉贡献。因此
$$
\mathcal C(A)=\gamma^{-1}\sum_{a_j b_j>0}a_jb_j f_j
\ \ge\ \gamma^{-1} k S_{12}=\mathcal C(B).
$$
若取等，则每个混合列都有 $f_j=k$，故 $H=J_j$。两轴上的约束 $H_{11}\ge\|Z_{11}\|_t,\ H_{22}\ge\|Z_{22}\|_t$ 于是均取等，且每个正边际都实现对应的 Hölder 等号（纯列由其自身的接触得出）。Schatten $s$ 单位球严格凸，因而同一行所有正边际归一后相同。由 [G01](G01-common-row-gram.md) 得 $\gamma\le1$，矛盾。这里不要求 $Q$ 正定。

## 3. 两种相反方向的二阶比较

原始行伸缩直接给出
$$
g_s(A^\kappa,z)\le g_s(B^\kappa,z)
$$
且 $z=0$ 等号成立。因此 $\operatorname{tr}P A^t=\operatorname{tr}P B^t$，用 (1) 得
$$
\mathcal D_s(A^\kappa)\ge\mathcal D_s(B^\kappa).
\tag{4}
$$

现用三条独立射线。对 $z$ 在零附近，令 $B_z=D_z B D_z$。由于 $D_z B_z^\kappa D_z$ 在零点为 $S=\sum_j v_jv_j^T$，可连续选择 $\lambda_j(z)>0$ 使
$$
\sum_j\lambda_j(z)v_jv_j^T=D_z B_z^\kappa D_z.
$$
即保留其余权重为一，仅在选出的三个线性无关外积上解三个实线性方程，零点时三权都为一。取实际列 Gram 为 $\lambda_j(z) D_z^{-1}Q_jD_z^{-1}$，则总和为 $Q'_z$，对应的压缩 Gram 恰为 $B_z^\kappa$。G04 接触式和全局极大性依次给出
$$
\begin{aligned}
\gamma\operatorname{tr}B_z^t
&=\operatorname{tr}(D_z A D_z)Q'_z\\
&\le\|D_z A D_z\|_t\,\|Q'_z\|_s
\le\gamma \|D_z A D_z\|_t\,\|B_z^\kappa\|_s.
\end{aligned}
$$
即 $g_t(B,z)\le g_t(A,z)$，在零点取等。用 (1) 及两端相同的行质量即得
$$
\mathcal D_t(A)\le\mathcal D_t(B).
\tag{5}
$$
三列相互独立这一条件只在以上邻域重配中使用。

## 4. 两个严格单调的标量比值

对 $0\le r<1$，记
$$
U(r)=\frac{L_t(1,r)}{(1-r)(1-r^\kappa)},\qquad
V(r)=\frac{L_s(1,r^\kappa)}{(1-r)(1-r^\kappa)}.
$$
(2)、(4)、(5) 中 $\mathcal D_t$ 和 $\mathcal D_s$ 是相同非负交叉权重分别乘上 $U,V$ 后求和。下面证明 $U$ 和 $V/U$ 对 $r$ 均严格递增；$U(0)=\kappa,\ V(0)=1/\kappa$。

令 $r=\exp(-2x)$，$x>0$。代入定义得到
$$
2U=\kappa(\coth x\coth(\kappa x)+1)-\operatorname{csch}^2 x,\quad
2V=\kappa^{-1}(\coth x\coth(\kappa x)+1)-\operatorname{csch}^2(\kappa x).
$$
$U$ 对 $x$ 的导数严格负等价于
$$
\kappa\sinh x\cosh(\kappa x)\sinh(\kappa x)
+\kappa^2\cosh x\sinh^2 x-2\cosh x\sinh^2(\kappa x)>0.
$$
左边乘四展开，$x^{2j}/(2j)!$ 的系数为
$$
(\kappa-2)(2\kappa+1)^{2j}-(\kappa+2)(2\kappa-1)^{2j}
+\kappa^2 3^{2j}+4-\kappa^2.
$$
它在 $j=0,1,2$ 均为零。因此作为作用于 $u^j$ 的四节点线性组合，恰为节点 $1,9,(2\kappa-1)^2,(2\kappa+1)^2$ 上三阶差商的正倍数（最大节点的系数严格正）。节点严格递增，$j\ge3$ 时三阶导数在正轴严格正，故导数符号成立。

再令 $w=2x$，$C=1+\cosh((\kappa+1)w)-\cosh(\kappa w)-\cosh w$。直接化简得
$$
\kappa^2 V/U=
\frac{C-2\kappa(\cosh w-1)}
{C-2\kappa^{-1}(\cosh(\kappa w)-1)} .
$$
两级数从 $w^4$ 起。记 $y=\kappa^2,\ z=(\kappa+1)^2$。对 $j\ge2$，分母中 $w^{2j}/(2j)!$ 的系数
$$
b_j=z^j-(1+2/\kappa)y^j-1=z(z^{j-1}-1)-(z-1)(y^{j-1}-1)>0.
$$
分子对应系数为 $b_j+2\kappa(y^{j-1}-1)$。因 $z>y>1$，$(z^{j-1}-1)/(y^{j-1}-1)$ 严格递增（用等比数列之和，逐项比严格递增），所以分子与分母的逐项系数比严格递减。因此整个商对 $w>0$ 严格递减：商求导通分后，按指标大小配对，每对的符号都是较高指标系数比减较低指标系数比的符号。两项严格单调性由连续性延及 $r=0$。

若所有耦合谱比均 $\ge r_0$，则 (3) 给 $\mathcal D_t(A)\ge U(r_0)\mathcal C(A)>\mathcal D_t(B)$，违背 (5)。若所有耦合谱比均 $\le r_0$，用 $V/U$ 的单调性和 (5) 得 $\mathcal D_s(A^\kappa)\le\mathcal D_s(B^\kappa)$；为与 (4) 相容，必须每个耦合谱比都等于 $r_0$，这又已由第一种情形排除。于是必须严格跨越。

## 5. 一个不依赖维数的夹逼

置
$$
a=\frac{2\kappa-1}{\kappa^2(\kappa-2)},\qquad
b=\frac{\kappa+1}{\kappa(\kappa-2)}.
$$
有 $aU(r)-V(r)\ge b$，且 $0<r<1$ 时严格。事实上上式左边减 $b$ 再乘 $8\sinh^2x\sinh^2(\kappa x)$，等于
$$
(b-2a)(\cosh(2\kappa x)-1)+(b+2)(\cosh(2x)-1)
-b(\cosh(2(\kappa-1)x)-1).
$$
级数中 $(2x)^{2j}/(2j)!$ 的系数为
$(b-2a)\kappa^{2j}+(b+2)-b(\kappa-1)^{2j}$。在 $j=1,2$ 取零，且 $b-2a=(\kappa-1)/\kappa^2>0$；将各权重先乘其节点，便是三节点 $1,(\kappa-1)^2,\kappa^2$ 上作用于 $u^{j-1}$ 的二阶差商的正倍数，故 $j\ge3$ 时严格正。

由于已经有正谱比的耦合对，求和并用 (4)、(5) 得到
$$
1<\frac{\mathcal C(A)}{\mathcal C(B)}
<\frac{aU(r_0)-V(r_0)}{b}.
$$
它是必要的定量检验，不单独排尽谱比分布横跨 $r_0$ 的三列情形；尤其不能把三列邻域重配无条件用于两列极值。

