# L22 总引：$p=12/7$ 的下界严格极值至多两条标量射线

**结论。** 固定两个有限输出维数，允许任意有限块列数和相容列宽。实、复均可。假设存在下界反例，取
$\|C_p(T)\|_p/\|T\|_p>1$ 的全局最大点，$p=12/7$。则非零标量列 $c_j=(\|T_{1j}\|_p,\|T_{2j}\|_p)^\top$ 至多在两条射线上；等价地，它们的外积不能张成实二阶对称阵空间（任三条相异射线给 Vandermonde 满秩，含轴）。因此若有违例，同两个输出维数中**两列也会有违例**。一般两列仍未在本链中排除，不能据此报告该指数的原题全解。经典证明加可重放证书，未 Lean。

1. **量词与符号。** 由 [L01 §2](L01-positive-signed-span.md) 在正则化量为零时，固定输出但不固定列宽、列数可取最大点，并可保持极值而消去外积相关列。所以下文可以直接反设任一最大点含三条独立外积。按 [L05 §§1–3](L05-three-ray-lower-bound.md)，置 $q=p/(2-p)=6,\ s=6/7,\ S=C_p(T)C_p(T)^\top,\ \gamma=\|TT^*\|_s/\|S\|_s<1$，
$W=(TT^*/\gamma)^{1/7},H=S^{1/7}$，共除以 $H$ 原最大谱值。$H$ 谱为 $1,\rho$ 且 $0<\rho<1$；短行在顶谱点权 $w\in(0,1/2]$。记 $\Delta_i=\mathcal W_i(W)-\mathcal W_i(H)$，$\mathcal W_i(A)=\operatorname{tr}P A^i(I-P)A^{6-i}$。$P$ 为短行投影。L05 保留带符号 Euler 和支撑广义逆，故零槽、负梯度、奇异 Gram 均不妨碍其行质量配平、$\Delta_1>0$ 及三独立外积下的曲率方向。
2. **半幂无缝区。** 写 $t=\rho^{3/2},\ r=t^2=\rho^3,\ c=w/[(1-w)r]$。由 [L21a](L21a-all-lower-half-powers.md)，$\Delta_3\ge0$。具体 $c\ge1$ 时用 [L20 总引](L20-index-balanced-three-rays.md) 选图，接缝为 $t=7/320,.17,.20,.28,.40$、$w=.20$ 及小谱的 $w=t^{5/3}/(1+t^{5/3})$。$c\le1$ 时按 $t\le.005$ 用 [L21](L21-small-spectrum-low-weight.md)，$[.005,.40]$、$[.40,.45]$ 依次用 L21a 图 0、1，$t\ge.45$ 用 [L20a](L20a-half-power-row-shifts.md) 图 3。各接缝均任选一整组，不拼接不同移位。
3. **相反矩与极点。** 短行矩 $D_i=w+(1-w)\rho^i$，质量 $\operatorname{tr}P W^6=D_6$。[L17a §1](L17a-dual-moment-large-spectrum.md) 用真实带符号对偶得 $\|P W^5P\|_{6/5}<D_5$；配合上一步，恰是 [R16 (1)](R16-sixth-mixed-moments.md)。注意 R16、[L22](L22-sixth-lower-long-poles.md) 的 $r$ 是此处的 $\rho$。三独立外积下由 [L19](L19-two-channel-support.md) 在 $q=6,a=2$ 的支撑有 $\Delta_2+R\Delta_1\le0,\ R>0$。$c\ge1$ 时 L20 总引已经排除；$c\le1$ 时，$\tau\le0$ 用 R15，$0<\tau\le R$ 用 R16，$\tau>R$ 用 L22 **下侧**长行伸缩及互补压缩，在 $w=w_*$ 处图 A、B 闭接，得到 $\Delta_2\ge0$。故无一可能。这里没有把 R16a 高侧极值假设用于低侧。
