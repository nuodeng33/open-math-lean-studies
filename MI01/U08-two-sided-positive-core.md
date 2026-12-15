# U08：两列四个可逆块的正交叉比与双侧共同对角核

**范围。** [U03](U03-square-output-reduction.md) 在相同输出上限上取得的上界全局极大值，$2<p<\infty$，两列均为混合列。压缩并选取宽度后四块都是可逆 $n\times n$ 矩阵。以下是必要结构，不排除一般两列极值；有零块时不适用。经典推导，未 Lean。

记 $s=p/2$，$\gamma=\|TT^*\|_s$ 且 $\|C_p(T)\|_p=1$。写
$$
T=\begin{pmatrix}A&B\\C&D\end{pmatrix},\quad
Z_L=(TT^*/\gamma)^{s-1}=\begin{pmatrix}X&K\\K^*&Y\end{pmatrix},\quad
Z_R=(T^*T/\gamma)^{s-1}=\begin{pmatrix}\widetilde X&J\\J^*&\widetilde Y\end{pmatrix}.
$$

## 1. 左右接触与正交叉比

由 G05–G06，$K$ 可逆，存在 $L_1,L_2\succ0$ 满足
$$
AC^{-1}=L_1^{-1}K,\qquad BD^{-1}=L_2^{-1}K.
$$
故
$$
BD^{-1}CA^{-1}=L_2^{-1}L_1
$$
相似于正定矩阵，特别地全部谱值实且严格正，矩阵可对角化，重根亦不出现非平凡 Jordan 块。这里没有从斜率大小推出谱都在 $1$ 的某一侧。

同样 $J$ 可逆，并有 $\widetilde L_1,\widetilde L_2\succ0$ 使
$$
A^*B^{-*}=\widetilde L_1^{-1}J,\qquad
C^*D^{-*}=\widetilde L_2^{-1}J.
\tag{1}
$$
注意不需要把 $T^*$ 假设为允许任意新增列的另一全局极值。固定现有四个方块的尺寸，转置共轭保持分子及压缩表范数，故 $T^*$ 在这个固定尺寸类内仍使比值最大。固定其任一列的两正定对角边际，方形宽度允许全部酉极分解方向。由 Hölder 和全局极大性，原方向必须使 $Z_R$ 上的线性支撑最大；若 $J$ 不可逆，则按 G05 在零奇异方向选择两种符号的**酉**极因子即可得到两个不同且同样最优的总 Gram，违反严格凸性下的支撑点唯一性。可逆后 G06 (2) 的代数极分解给出 (1)。

## 2. 同时对角化的核

存在可逆矩阵 $P,R,U,V$ 和正对角阵 $\Delta,\Omega$，使
$$
T=
\begin{pmatrix}P&0\\0&R\end{pmatrix}
\begin{pmatrix}I&\Delta\\I&I\end{pmatrix}
\begin{pmatrix}U^*&0\\0&V^*\end{pmatrix},
\qquad
P^* K R=I,\qquad U^* J V=\Omega .
\tag{2}
$$
而且
$$
P^*L_1P=I,\qquad P^* L_2 P=\Delta^{-1},\qquad
U^*\widetilde L_1U=\Omega\Delta,\qquad U^*\widetilde L_2U=\Omega .
\tag{3}
$$

证明：先对两正定矩阵作合同同时对角化，取 $P$ 满足 (3) 的前两式。置 $R=K^{-1}P^{-*}$，则 $AC^{-1}R=P$，$BD^{-1}R=P\Delta$。取 $U^*=R^{-1}C,\ V^*=R^{-1}D$，立得 (2) 的块分解。于是
$$
A^*B^{-*}=U\Delta^{-1}V^{-1},\qquad C^*D^{-*}=UV^{-1}.
$$
代入 (1) 得 $M=U^*JV=U^*\widetilde L_2U\succ0$，以及 $U^*\widetilde L_1U=M\Delta$。左侧 Hermitian，所以 $M$ 与 $\Delta$ 交换。在 $\Delta$ 每个重谱空间内作同一个酉基变换，将 $P,R,U,V$ 同时右乘此酉阵，不改变 (2) 的块分解和第一条归一式，并使 $M$ 对角，即得 $\Omega$。

## 3. 真实剩余自由度

$T$ 可逆当且仅当 $1\notin\operatorname{spec}\Delta$，且 $\dim\ker T$ 恰为 $\Delta$ 中等于 $1$ 的坐标数（对中间核直接消元）。若 $P^*P,R^*R,U^*U,V^*V$ 全在上述共同坐标中对角，则由极分解可去掉外侧酉阵，得到相容对角块，属于 [Ma 的已知定理一](https://doi.org/10.5281/zenodo.24859002)。更一般地，若四个外 Gram 和 $\Delta$ 保持同一非平凡正交分解，各子空间上可递归做小尺寸研究；如各子问题的上界成立，则由 Ma 定理一的逐项幂凹性与齐次性合并即得原上界。

但一般 $P,R,U,V$ 并非酉矩阵，不能在 Schatten 范数里消掉。尤其交叉比对角化不意味着原块族相容对角化。该归约把困难集中到外侧四个正定 Gram 与共同对角核的耦合上，不声称已完成两列排除。

