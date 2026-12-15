# U07：两列逆伸缩的精确一阶失配和二阶修正

**范围。** 设 $2<p<3$，采用 [U04](U04-three-column-curvature.md) 的记号，$s=p/2,\ \kappa=1/(s-1)>2,\ t=\kappa+1$。这里讨论上界非线性全局极大值 $\gamma>1$ 有一个两列实现的情形。仅经典证明，未 Lean。不是声称对所有两列输入都已证明原比较。

## 1. 命题

沿用 $A=Z,\ B=S^{1/\kappa}=H/\gamma$。具体两列写成
$$
V=(v_1,v_2),\qquad v_j=(a_j,b_j)^T,\qquad S=VV^T,\qquad w_j=a_j b_j,\qquad w=w_1+w_2>0.
$$
因 $S\succ0$，可换列使 $\Delta=\det V>0$。令 $P$ 表示第一轴投影或第一行投影，$D_z=\exp(zP/2)$，定义
$$
R=\left.\frac{d}{dz}(B+zP)^t\right|_{z=0},\qquad
g=\Delta(V^{-1}R V^{-T})_{12}.
$$
记 $\delta=\mathcal C(A)-\mathcal C(B)>0$，其中 $\mathcal C,\mathcal D$ 如 U04。则
$$
\mathcal D_s(A^\kappa)\ge\mathcal D_s(S),\qquad
\mathcal D_t(A)-\mathcal D_t(B)\le 2(g/w)^2\delta.
\tag{1}
$$
特别地，若 $g=0$，则 U04 的谱比跨越及夹逼、U05 的一元谱上限和 U06 的统一小违例上限，全部适用于此两列极值。

## 2. 匹配标量外积的一阶角度

设 $B_z=D_z B D_z$ 和 $R(z)=D_z B_z^\kappa D_z$。则 $R(0)=S$ 且 $R'(0)=R$。验证后一式，在 $B$ 的谱基中对 $P$ 的 $(x,y)$ 分量乘上的系数是
$$
\frac{x^\kappa+y^\kappa}2+
\frac{x+y}{2}\frac{x^\kappa-y^\kappa}{x-y}
=\frac{x^t-y^t}{x-y},
$$
相等谱值时取连续极限。

把 $R(z)=V(z)V(z)^T$，要求 $V(0)=V$，并令 $M=V^{-1}V'(0)$。设 $G(z)=V^{-1}R(z)V^{-T}$。必要条件为 $M+M^T=G'(0)$。取两对角元为 $G'(0)$ 对角元的一半，取
$$
M_{21}=\frac{g w_1}{\Delta w},\qquad
M_{12}=\frac{g w_2}{\Delta w}.
\tag{2}
$$
这确实满足必要条件。若两列均混合，则可取 $V(z)=V G(z)^{1/2}\exp(z(M-G'(0)/2))$，因指数中的生成元反对称，该分解精确且一阶正确；邻域内表保持逐项正。

若有纯列，只可能是第一列纯上或第二列纯下。第一列纯上时 $w_1=0$、$M_{21}=0$，取 $G(z)=N(z)N(z)^T$ 的正对角上三角分解，$V(z)=V N(z)$，则第一列保持纯上且一阶与 (2) 相符。第二列纯下时取正对角下三角分解。故任何情况下都不引入负块范数，也不对原为零的块强行指定归一形状。

## 3. 跟踪接触损失

对混合列记 $\eta_j=(f_j-k)/\gamma>0$（U05），$r_j=b_j/a_j$。有
$$
B-J_j/\gamma=\eta_j
\begin{pmatrix}r_j&-1\\-1&1/r_j\end{pmatrix},
\qquad \delta=\sum_{w_j>0}w_j\eta_j.
$$
按列保留原有归一形状，只将两个块范数变为 $v_j(z)$ 的相应分量，再对输出作 $D_z^{-1}$，记所得总 Gram 为 $Q'_z$。压缩 Gram 恰为 $B_z^\kappa$。每个混合列在支撑中的损失为
$$
v_j(z)^T(B-J_j/\gamma)v_j(z)
=\frac{\eta_j}{w_j}\big(b_j a_j(z)-a_j b_j(z)\big)^2.
$$
括号在零点为零，一阶导数对第一列为 $-\Delta M_{21}$，对第二列为 $\Delta M_{12}$。故总损失为 $(g/w)^2\delta z^2+o(z^2)$，纯列保持在原轴，损失恒零。

写 $g_t(A,z)=\operatorname{tr}(D_z A D_z)^t$。利用 G04 全局最优性和 Hölder，
$$
g_t(B,z)-(g/w)^2\delta z^2+o(z^2)
=\gamma^{-1}\operatorname{tr}(D_z A D_z) Q'_z
\le g_t(A,z)^{1/t} g_t(B,z)^{\kappa/t}.
$$
两边在零点归一为一，$g_t(A,z)$ 与 $g_t(B,z)$ 一阶相同（由原始伸缩的 U04 (4)）。用 U04 (1) 取二阶，即得到 (1)。若追求更小的惩罚，可在 $\Delta M_{21}+\Delta M_{12}=g$ 下直接最小化上述两个平方项之和，将 $(g/w)^2\delta$ 换为
$$
\frac{g^2}{\sum_{w_j>0} w_j/\eta_j},
$$
只有一个混合列时另一项强制为零；两项都正时这是加权 Cauchy–Schwarz 的取等值，不大于原惩罚。

## 4. 吸收条件

令 $a,b$ 为 U04 §5 的两个正系数，并记
$$
q=\frac{2a}{b}(g/w)^2
=\frac{2(2\kappa-1)}{\kappa(\kappa+1)}(g/w)^2.
$$
若 $q<1$，将 (1) 代入 U04 §5 逐谱对的不等式，即
$$
b\mathcal C(A)\le a\mathcal D_t(A)-\mathcal D_s(A^\kappa)
\le b\mathcal C(B)(1+G_\kappa(r_0))+b q\delta .
$$
这里 $r_0$ 是 $B$ 的小大谱比，$G_\kappa$ 见 U05。故 $(1-q)\delta\le\mathcal C(B)G_\kappa(r_0)$，用 U05 (2) 的严格下界和 U06 得
$$
1-\gamma^{-1}<
\frac{E_\kappa(r_0)}{1-q}<
\frac{A_\alpha}{91(1-q)},\quad
\alpha=1/\kappa,\quad
A_\alpha=(1-\alpha)(1-2\alpha)/(1+\alpha).
$$
$q\ge1$ 时不做除法，(1) 仍成立。一般两列未必满足这个吸收条件。

## 5. 对每个标量 Gram 的唯一零失配两列分解

给定任意 $S\succ0,\ S_{12}>0$，令 $B=S^{1/\kappa}$。在所有非负两列分解 $VV^T=S$ 中，模交换两列，恰有一个满足 $g=0$，且该分解逐项严格正。证明如下。

记 $Y=S^{-1/2} R S^{-1/2}$。在 $B$ 的谱基中，其两个谱值记为 $x>y>0$（此处 $x,y$ 指 $B$ 的谱值）。$P$ 是秩一投影，两个对角元均正。$R$ 为 $P$ 逐项乘上 $u^t$ 的一阶差商。故 $\operatorname{tr}Y=t$ 且 $\det Y<0$，后者用
$$
\frac{x^t-y^t}{x-y}>t(xy)^{(t-1)/2}
$$
即可；令 $x/y=e^{2z}$，这等价于 $\sinh(tz)>t\sinh z$。因此 $Y$ 的谱值为 $\mu_-<0<t<\mu_+$。

在原行基中有 $0<R_{12}<t S_{12}$。事实上，对于任一对角坐标投影 $P_i$，$(B+zP_i)^t$ 的非对角元等于 $B_{12}$ 乘 $u^t$ 在两个移动谱值上的一阶差商。两谱值导数是对应的投影对角元，非负且和为一；一阶差商对两正节点都严格递增且偏导严格正，可由 $\int_0^1 t(\lambda x+(1-\lambda)y)^{t-1}d\lambda$ 看出。因此两个方向的非对角导数都严格正，而和为 $t(B^\kappa)_{12}=tS_{12}$。

于是
$$
\frac{R-\mu_- S}{\mu_+-\mu_-},\qquad
\frac{\mu_+ S-R}{\mu_+-\mu_-}
$$
分别是秩一 PSD 阵（来自 $Y$ 的谱投影与 $S^{1/2}$ 的合同），且非对角元都严格正，故各自有唯一严格正的列平方根。把这两列合成 $V$ 就有 $V^{-1} R V^{-T}$ 对角。反过来，$S^{-1/2}V$ 必是 $Y$ 的正交特征基，因谱简单且要求列非负，只剩交换次序的自由。此点仅说明零失配条件对每个 $S$ 都有实在的正两列代表；**没有证明可把给定的矩阵极值沿此标量分解旋转而保持矩阵目标。**

