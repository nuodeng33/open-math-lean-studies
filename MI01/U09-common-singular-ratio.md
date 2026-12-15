# U09：所有二阶复块具有同一奇异值比时的双向比较

**结论。** 设 $T$ 是两行、任意有限列数的分块矩阵，每块为复 $2\times2$ 矩阵。若存在同一个 $\rho\in[0,1]$，使每块的奇异值可写成
$$
(a_{ij},\rho a_{ij}),\qquad a_{ij}\ge0 ,
$$
则
$$
\|T\|_p\le \|C_p(T)\|_p\quad(2\le p<\infty),\qquad
\|T\|_p\ge \|C_p(T)\|_p\quad(1\le p\le2).
\tag{1}
$$
允许零块。无需预设行列式相位、块之间共用奇异向量或总 Gram 配对。这里 $2\times2$ 指每个单块的实际大小，不是仅仅限制块表为两行两列。以下仅为经典证明，未 Lean，未主张首创。一般高维块或奇异值比各异的二阶块未被本命题解决。

## 1. 两项输入及边界

**Schatten Hanner。** 令
$$
F_p(x,y)=(x+y)^p+|x-y|^p,\qquad x,y\ge0.
$$
对于任意同形复矩阵 $X,Y$，$p\ge2$ 时
$$
\|X+Y\|_p^p+\|X-Y\|_p^p\le F_p(\|X\|_p,\|Y\|_p).
\tag{2}
$$
对于 $1\le p\le2$ 不等号反向。上端见 [Heinävaara, *Tracial joint spectral measures*, Corollary 1.1](https://arxiv.org/html/2310.03227v1) 及该文式 (1)。原文 Corollary 1.1 只写 $p\ge2$；下端使用同文 [Corollary 1.5 及其后的二维实线性组合归约](https://arxiv.org/html/2310.03227v1) 和经典实 $L_p$ Hanner 下界。也可从上端直接对偶：若 $1<p<2$，取 $q=p/(p-1)$、$x=\|X\|_p,y=\|Y\|_p$，$a=(x+y)^{p-1}$、$b=\operatorname{sgn}(x-y)|x-y|^{p-1}$，取单位 Schatten $q$ 范数的支撑矩阵 $X',Y'$。令 $U=(a+b)X',V=(a-b)Y'$，把 $U+V,U-V$ 分别与 $X+Y,X-Y$ 内积取实部再相加，结果为 $2F_p(x,y)$。由 Hölder 和上端 (2)，此数不超过
$$
2F_p(x,y)^{1/q}(\|X+Y\|_p^p+\|X-Y\|_p^p)^{1/p}.
$$
零值直接处理，$p=1$ 用连续性。矩形矩阵可补零，整个论证不要求 $X,Y$ 或 $X\pm Y$ 正定或可交换。$F_p$ 对两个非负变量分别非减，由分段微分或直接比较可见。

**逐块为酉阵的非负倍数。** 若 $W_{ij}=b_{ij}U_{ij}$，$U_{ij}$ 是同阶 $d\times d$ 酉阵、$b_{ij}\ge0$，则 $W$ 已满足 (1) 的相应比较，且 $\|C_p(W)\|_p=d^{1/p}\|(b_{ij})\|_p$。直接地，$WW^*$ 的两对角块为 $uI,vI$，其中 $u=\sum b_{1j}^2,v=\sum b_{2j}^2$，交叉块的每个奇异值 $\sigma$ 不超过 $w=\sum b_{1j} b_{2j}$。对交叉块作奇异值分解，得到 $d$ 个二阶 Hermitian Gram，对角都是 $u,v$，非对角分别是 $\sigma$。由二阶谱公式，迹 $p/2$ 次幂随 $\sigma$ 在上端不减、在下端不增。逐项与 $\sigma=w$ 比较即得。

若原表无混合列，则任一 $p$ 直接逐行比较各左 Gram 之和：指数 $s=p/2\ge1$ 用 Schatten 三角不等式，$0<s<1$ 用 PSD 锥上的反三角不等式（将两个非零项按各自 Schatten $s$ 拟范数归一后用 $\operatorname{tr}X^s$ 凹性）。下设有混合列；$p=2$ 恒为等式。

## 2. 固定奇异值，在极值取向上消去行列式相位

本节处理 $\rho>0$。固定每个块的两奇异值，独立改变各块的左右酉因子；这是紧空间，且不改变压缩表。给定 $\epsilon>0$，令 $s=p/2$，在这个空间上对
$$
T\longmapsto\operatorname{tr}(TT^*+\epsilon I)^s
$$
于 $s>1$ 取最大，于 $s<1$ 取最小。记极值取向仍为 $T$，$Q=TT^*$，令 $K$ 为 $Z=(Q+\epsilon I)^{s-1}$ 的上右交叉块。正则化的目的是即使 $Q$ 奇异、$s<1$，仍可用普通切平面导数。

在极值点，当一列的左 Gram 两个对角块都保持不变时，交叉方向须使 $\operatorname{tr}ZQ$ 在同方向取极值，且不同总 Gram 不能共享该线性极值。确实，上端严格凸给
$\operatorname{tr}(Q'+\epsilon I)^s>\operatorname{tr}(Q+\epsilon I)^s+s\operatorname{tr}Z(Q'-Q)$ 对 $Q'\ne Q$ 成立；下端由严格凹得反向。与最值比较即得上述结论。

对任一混合列写上下块为 $U,V$，$A=UU^*, B=VV^*$ 均正定。固定 $A,B$ 的全部交叉块为 $A^{1/2} W B^{1/2}$，其中 $W$ 是二阶酉阵。这些选择均保留原块奇异值。线性目标的可变部分为 $2\operatorname{Re\,tr}(A^{1/2}KB^{1/2})^* W$。若 $K$ 奇异，在零奇异方向选择相反符号的酉对齐，上端或下端各自都有两个不同的最优交叉块，矛盾。因此 $K$ 可逆。由酉极分解，若 $C=A^{1/2}K B^{1/2}$，则
$$
W=\pm(CC^*)^{-1/2} C,\qquad
UV^{-1}=\pm A^{1/2}(CC^*)^{-1/2}A^{1/2}K ,
$$
上端取正、下端取负。前因子去掉整体符号后正定，且二阶矩阵取负不改变行列式。所以所有混合列的 $\det U/\det V$ 有同一相位，即 $\det K$ 的相位。

对两条输出块行和各个输入块列分别乘标量酉相位，相应块的行列式乘以行、列相位乘积的平方。先在第一行统一抵消上述相对相位，再按列消去各列剩余的共同相位；纯列只需消去其唯一非零行列式的相位。这样所有块行列式都非负实。整个变换只是全表两侧的分块对角酉变换，不改变总奇异值和任何块奇异值。$\rho=0$ 时所有行列式原已为零，直接进入下一节，无须极值取向。

## 3. Spin flip 与 Hanner 等常数拼合

令
$$
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
M^\sharp=J\overline M J^*
$$
并对整个块表逐块作此操作。因 $T^\sharp=(I_2\otimes J)\overline T(I_N\otimes J)^*$，$\|T^\sharp\|_p=\|T\|_p$。对二阶酉阵 $U$ 有 $U^\sharp=\overline{\det U}\,U$，可逐项验证。于是若
$M=U\operatorname{diag}(a,\rho a)V^*$ 且 $\det M\ge0$，则
$$
M^\sharp=\overline{\det U}\det V\ U\operatorname{diag}(\rho a,a)V^*.
$$
当 $a\rho>0$ 时前面的相位等于一。当 $\rho=0$ 时虽相位可以任意，它只乘在另一个正交奇异方向上。因此 $M+M^\sharp$ 和 $M-M^\sharp$ 总是分别为 $(1+\rho)a$ 和 $(1-\rho)a$ 倍的酉阵，零倍情形也允许。

置 $X=T+T^\sharp,\ Y=T-T^\sharp,\ c=2^{1/p}\|(a_{ij})\|_p$。由第 1 节的酉块比较，$\|X\|_p,\|Y\|_p$ 在上端分别不大于 $(1+\rho)c,(1-\rho)c$，在下端分别不小于它们。代入 (2)，在上端得
$$
2^{p+1}\|T\|_p^p
\le F_p((1+\rho)c,(1-\rho)c)
=2^{p+1}(1+\rho^p)\|(a_{ij})\|_p^p
=2^{p+1}\|C_p(T)\|_p^p.
$$
下端所有不等号反向。这已证明行列式相位对齐表的比较。

对一般初始表，$\rho>0$ 时在第 2 节的极值取向上使用此比较。令 $\epsilon\downarrow0$，在固定奇异值的紧空间中取一个收敛子列，联合连续性保证极限取向仍支配初始表（上端不小、下端不大），且仍满足第 3 节的比较。由压缩表固定即得 (1)。

## 4. 范围示例和边界

在 [U08](U08-two-sided-positive-core.md) 实际属于两列均混合且四块可逆的上界全局极值时，若真实行维 $n=2$，左交叉比正性本已足以对齐行列式相位；第 2 节另作固定奇异值的极值化，正是为了不把这一前提施加给任意输入。

并非只在 [G01](G01-common-row-gram.md) 或 [Ma 定理二](https://doi.org/10.5281/zenodo.24859002) 的配对 Gram 上重述。取
$$
A=\operatorname{diag}(2,1),\quad R=\begin{pmatrix}3&-4\\4&3\end{pmatrix},
\quad T=\begin{pmatrix} A& JA\\ AJ&2RA\end{pmatrix}.
$$
各块奇异值分别为 $(2,1),(2,1),(2,1),(20,10)$。第一行两左 Gram 不成比例，转置共轭后的第一行也不成比例。把总 Gram 写成 $\begin{psmallmatrix}X&K\\K^*&Y\end{psmallmatrix}$，对 $TT^*$ 和 $T^*T$，$[Y,K^*K]$ 的上右元素分别为 $16416$ 和 $-87264$，故两种取向都不配对。此例只核实上述特例之间的边界，不证明文献中没有别的方法。$\rho=0$ 与 Audenaert 的全部块秩至多一情形重合；$\rho=1$ 即第 1 节的酉倍数情形。

**有限扩展。** 若每块实际为 $2d\times2d$，每块可写为 $a_{ij} U_{ij}\operatorname{diag}(I_d,\rho I_d)V_{ij}^*$，其中所有酉因子都在 $M\mapsto J_d\overline M J_d^*$ 下不变、$J_d=\begin{psmallmatrix}0&-I_d\\ I_d&0\end{psmallmatrix}$，则第 3 节以 $2d$ 替换块维数原样成立。不能仅凭奇异值有两个等重数就假设存在这种相容的 symplectic SVD，也不把第 2 节的二阶相位论证移用于一般 $2d$ 阶块。

