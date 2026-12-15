# L01：下界反例归约中的正列、签列与联合行秩

**经典证明，非 Lean，未解决一般 MI-01。** 固定 $1<p<2$，$s=p/2$。目标是给严格下界反例增加结构约束，尤其针对 $3/2<p<2$ 的两正一签分支。这里的结论不依赖 U01，也不假设任何已有区间定理；尚不主张优先权。

## 1. 精确量词

固定两块行的尺寸 $m,n\ge1$，允许任意有限块列数与任意相容列宽，实、复均可。令
$$
 F_j=\binom{A_j}{B_j},\quad T=[F_1\ \cdots\ F_N],\quad
 Q=TT^*,\quad C=C_p(T)=[c_1\ \cdots\ c_N],\quad
 c_j=(a_j,b_j)^t=(\|A_j\|_p,\|B_j\|_p)^t,\quad S=CC^t.
$$
对 $\varepsilon>0$，定义
$$
 M_\varepsilon(Q)=Q+\varepsilon(\operatorname{tr}Q)I_{m+n},\qquad
 \Phi_\varepsilon(Q)=\operatorname{tr}M_\varepsilon(Q)^s,\qquad
 \Psi(C)=\operatorname{tr} S^s.
$$
若这些行尺寸下存在 $\|T\|_p<\|C\|_p$，则**对所有充分小的 $\varepsilon>0$**，存在一个不超过三列的非零 $T_\varepsilon$，使
$$
 \lambda=\min_{T\ne0}\frac{\Phi_\varepsilon(Q)}{\Psi(C)}<1
$$
在它处取得。它本身也是原题的严格反例，因为 $\operatorname{tr}Q^s\le\Phi_\varepsilon(Q)$。对这样的最坏点，取
$$
 Z=M_\varepsilon(Q)^{s-1}+\varepsilon\operatorname{tr}(M_\varepsilon(Q)^{s-1})I,\qquad
 J=S^{s-1}C .
$$
删去零列。称 $J_{1j},J_{2j}$ 均严格正为**正列**，其中一个非正、另一个严格正为**签列**。以下结论成立：

1. $J_{ij}>0$ 的每个块都满行秩。
2. **任意一正列和一签列已经联合张满整个行空间**，即 $\operatorname{rank}[F_+\ F_\sigma]=m+n$。特别地，存在这两类列时 $Q\succ0$。
3. 每个严格反例都自动有正列。在正则化最坏点上 $Z_{12}$ 满矩形秩 $\min(m,n)$。每个正列的秩为 $\max(m,n)$。若签列的非正项在上槽且该块非零，则上块秩为 $\min(m,n)$，整列秩为 $n$；上块为零时整列也有秩 $n$。下签对称。

这些是正则化全局最坏点的必要条件，不断言任意给定的未正则化违例或其极限点具有此秩。若某种符号恰在极限变为零，也不把极限的分型反推给每个 $\varepsilon$。

## 2. 极值存在、维数与可微性

原题严格违例在同一 $T$ 上由连续性对所有充分小的正 $\varepsilon$ 保持。分子分母对 $T$ 都是 $p$ 次齐次，可令 $\Psi(C)=1$。若现有列数超过三，保留 $S=\sum_j c_jc_j^t$ 不变，给 $F_j$ 乘 $\sqrt{w_j}$，权满足 $w_j\ge0$ 与 $\sum_j w_j c_jc_j^t=S$。实对称二阶阵的空间为三维；非零列的矩阵若线性相关，从 $w_j=1$ 沿一个非平凡零矩方向移动，因迹均正，方向有正有负，两端都有限。$Q$ 对 $w$ 线性，$M_\varepsilon$ 也是线性的，故 $\Phi_\varepsilon$ 沿此线段凹，至少一端不增。反复至不超过三列。

每列只需要其 Gram $Q_j=F_j F_j^*\succeq0$，可用宽 $m+n$ 的平方根重建。三列（不足补零）且 $\Psi=1$ 时，$\operatorname{tr} S\le1$，$\operatorname{tr}Q_j=\|A_j\|_2^2+\|B_j\|_2^2\le a_j^2+b_j^2$，所得 Gram 集闭且有界，故最小值取得。**这是全部列宽、全部有限列数的最小值**，不是固定每列宽度后的结论。因此在任一块列右边同步追加一条全零输入坐标不会改变分子、分母或最优性。三列思想见 [Ma 的两列归约稿](https://doi.org/10.5281/zenodo.24859135) 及[既有审计](https://itsdavis.com/solved-conjectures/results/audenaert-norm-compression/interval-audit/)；这里用的是齐次正则化后的兼容性。

若 $C$ 秩一，则 $\Psi(C)^{1/s}=\operatorname{tr}S$，且在 PSD 上的 Schatten $s$ 反三角不等式先拆两条整行的右 Gram，再拆各行的左 Gram，得 $\|T\|_p^2\ge\sum_j(a_j^2+b_j^2)$。这里反三角由迹幂凹性对归一化的两阵加权平均即得。若 $S_{12}=0$，各列仅落一行，$Q$ 块对角，用同一个反三角逐行即可。故在严格反例上 $S\succ0$ 且 $S_{12}>0$，无需在秩亏的 $S$ 上对负次幂作普通微分。

$S^{s-1}$ 正定且非对角元为负：二阶谱插值的非对角系数为递减函数 $x^{s-1}$ 的一阶差商。因此在 $c_j\ne0$ 时，$J_{ij}>0$ 蕴含对应槽非零；又由 $c_j^tJ_j>0$，上述分型穷尽非零列。并且 $JJ^t=S^{2s-1}=S^{p-1}$ 的非对角元严格为正，因为 $p-1>0$，严格递增函数的差商为正。所以至少有一列的两项同号且均非零，$c_j^tJ_j>0$ 排除双负，必有正列。此结论对任意严格反例都成立。

$T\ne0$ 时 $M_\varepsilon(Q)\succ0$，$Z\succ0$，并且 $d\Phi_\varepsilon=s\operatorname{tr}(Z\,dQ)$。

## 3. 正槽满秩与精确 Euler 系数

$\Phi_\varepsilon-\lambda\Psi\ge0$ 在最坏点取零。假设 $J_{1j}>0$ 而 $A_j^*x=0$，$\|x\|_2=1$。在本列新增的零输入坐标只给上块填 $\sqrt{\delta}x$，下块仍填零。于是
$$
 Q\longmapsto Q+\delta\binom{x}{0}\binom{x}{0}^{\!*},\qquad
 a_j\longmapsto(a_j^p+\delta^s)^{1/p}
     =a_j+\tfrac1p a_j^{1-p}\delta^s+o(\delta^s).
$$
另一槽和其余列完全不变。$\Phi_\varepsilon$ 增量为 $O(\delta)$，$\Psi$ 增量为 $J_{1j}a_j^{1-p}\delta^s+o(\delta^s)$，因 $d\Psi=p\langle J,dC\rangle$。$s<1$ 矛盾；下槽同理。若直接令 $\varepsilon=0$ 且 $Q$ 奇异，前者也可能是 $\delta^s$ 阶；若强制只在总支撑内补方向，又可能同时激活负槽。正则化正是为了避免这两个问题。

对每个非零上块设
$$
 P_j=A_jA_j^*,\qquad
 \alpha_j=\lambda J_{1j}a_j^{1-p}.
$$
则
$$
 (Z_{11}-\alpha_j P_j^{s-1})A_j=-Z_{12}B_j. \tag{1}
$$
负幂 $P_j^{s-1}$ 在支撑上取值、在核上定义为零。事实上增量 $\Delta$ 下，$d\Phi_\varepsilon=p\,\mathrm{Re}\operatorname{tr}\Delta^*(Z_{11}A_j+Z_{12}B_j)$，且 $da_j=a_j^{1-p}\mathrm{Re}\operatorname{tr}\Delta^*P_j^{s-1}A_j$。后一公式对非零但秩亏的块亦成立：对 Hermitian dilation 使用 $|x|^p$ 的连续一阶导数，零奇异值对矩阵导数贡献为零。取任意实线性方向便得 (1)。下块非零时相应式为
$$
 Z_{21}A_j+(Z_{22}-\beta_j(B_jB_j^*)^{s-1})B_j=0,\qquad
 \beta_j=\lambda J_{2j} b_j^{1-p}.
$$

**零槽不适用 (1)。** 若 $A_j=0$ 且 $B_j\ne0$，沿 $A_j=t\Delta$ 在 $t\downarrow0$ 的必要条件是
$$
 |\operatorname{tr}\Delta^* Z_{12}B_j|
 \le -\lambda J_{1j}\|\Delta\|_p.
$$
这是将复相位也纳入可行方向所得（实数时用两种符号）。不能由此断言 $Z_{12}B_j=0$。

## 4. 正签联合张满

交换行后可令 $J_{1\sigma}\le0$、$J_{2\sigma}>0$。$A_+$ 和 $B_\sigma$ 都满行秩。若 $A_\sigma=0$，$F_\sigma$ 已张满第二行，$F_+$ 在第一行上的投影满射，结论立即成立。

否则令 $L_j=Z_{11}-\alpha_jP_j^{s-1}$。有
$$
 L_\sigma\succ0,\qquad
 L_\sigma-L_+=\alpha_+ P_+^{s-1}-\alpha_\sigma P_\sigma^{s-1}\succ0
$$
因为 $\alpha_+>0$，$P_+\succ0$，而 $\alpha_\sigma\le0$。置 $D=-L_\sigma^{-1}Z_{12}$，由 (1)
$$
 A_\sigma=DB_\sigma,\qquad DB_+=L_\sigma^{-1}L_+A_+.
$$
从上行减去 $D$ 乘下行，等价地
$$
 \begin{pmatrix}I&-D\\0&I\end{pmatrix}[F_+\ F_\sigma]
 =\begin{pmatrix}L_\sigma^{-1}(L_\sigma-L_+)A_+&0\\ B_+&B_\sigma\end{pmatrix}.
$$
右侧两个对角矩形块都满行秩，故整体满行秩。不需要 $L_+$ 可逆或两行等维。

## 5. 交叉秩与签列形状

固定一正列的两个对角 Gram $P,R\succ0$。容许的交叉块均为 $P^{1/2}K R^{1/2}$，$\|K\|_{\rm op}\le1$。改变此交叉块不改 $C$。最坏点必须是线性泛函 $\operatorname{tr}ZQ'$ 在该可行集上的**唯一**最小者：若不同的 $Q'$ 使线性泛函不增，由严格凹性
$$
 \Phi_\varepsilon(Q')<\Phi_\varepsilon(Q)+s\operatorname{tr} Z(Q'-Q)
 \le \Phi_\varepsilon(Q).
$$
这里线性映射 $M_\varepsilon$ 单射（先取迹），故保留严格凹性。若 $P^{1/2}Z_{12}R^{1/2}$ 不满矩形秩，对其正奇异方向反对齐，在剩余左右零方向取两个相反符号的对齐便有两个极小收缩，矛盾。故 $Z_{12}$ 满矩形秩。极小收缩的较小一侧全部奇异值为一，故正列 Gram 的秩为 $\max(m,n)$，例如由单位对角块的 Schur 补即见。签列的非正上槽若非零，由 $A_\sigma=-L_\sigma^{-1}Z_{12}B_\sigma$ 及 $B_\sigma$ 满行秩得其秩为 $\min(m,n)$，整列的秩就是 $n$。

## 6. 复现与边界

运行 `python3 -I MI01/check_l01.py`。脚本用有理数检查正签行消元、非交换的两种长宽次序、零槽和单个正槽增量的必要阶数。合成例只满足所需的线性消元恒等式，不是完整 Euler 解，更不是原题反例。尚未排除满足这些约束的两正一签极值，也不把正则化点的满秩推到 $\varepsilon\downarrow0$ 极限。
