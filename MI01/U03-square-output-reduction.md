# U03：一般上界可约到等维真实行支持和可逆方块

**范围。** 仅为 $2<p<\infty$ 的上界违例归约，经典证明，未 Lean。这里与 [U02](U02-hermite-block-krylov.md) 固定不等维输出上限的设定不同：讨论一般上界时，先把两行输出上限选成相同的有限数 $N$。本归约不要求任意给定矩阵本身可同时化成方块。

设 $p=2s>2$，仍用 [G06](G06-common-kernel.md) 的 $Q,S,Z,K$。为区分输入块和左 Gram，写
$$
T=\begin{pmatrix}U_1&\cdots&U_d\\V_1&\cdots&V_d\end{pmatrix},\quad
Q_j=\binom{U_j}{V_j}\begin{pmatrix}U_j^*&V_j^*\end{pmatrix},\quad
A_j=U_jU_j^*,\quad B_j=V_jV_j^*.
$$
$Q=\sum Q_j=TT^*$，$a_j^2=\|A_j\|_s$、$b_j^2=\|B_j\|_s$，$S$ 是 $(a_j,b_j)^T$ 的外积之和。

**命题。** 固定两行输出上限 $N,N$，列数和列宽任意。若有混合列，则任一 [G04](G04-global-extremal-pencils.md) 非线性全局极大值的两行聚合真实支持维数相等，记作 $n\le N$。压到这两行支持后，所有非零列可各取**恰好** $n$ 列宽；每个非零输入块均为可逆的 $n\times n$ 方阵，混合列的两个方块都可逆。$K$ 也可逆。不声称 $n=N$，也不由此推断 $Q$ 可逆。

## 1. 补零方向上的右 Gram 扰动

在上述极值上设两行真实维数为 $m<n$，必要时先换行；非零混合列记作 $j$。G04 的正边际满秩性给出 $\operatorname{rank} U_j=m$、$\operatorname{rank} V_j=n$。两块输入空间相同，故有单位向量 $v$ 使 $U_jv=0$、$V_jv\ne0$。记 $\widehat v$ 为把它嵌入整个输入的第 $j$ 个列空间所得的向量。因 $m<n\le N$，第一行输出有一条未使用的单位方向 $u$，即对所有列 $i$ 都有 $U_i^*u=0$。

只把 $U_j$ 改为 $U_j+\sqrt{\epsilon}\,uv^*$，$\epsilon>0$，并记新矩阵为 $T_\epsilon$。由于第一行的该轴未用，
$$
T_\epsilon^*T_\epsilon=T^*T+\epsilon\widehat v\widehat v^* .
$$
$\widehat v\notin\ker T$，因为 $V_jv\ne0$。令 $P=T^*T$。由 $s>1$ 时迹幂的一阶导数（可对整个实轴使用 $x\mapsto (x_+)^s$ 的 $C^1$ 延拓），有
$$
\operatorname{tr}(T_\epsilon^*T_\epsilon)^s
=\operatorname{tr}P^s+s\epsilon\langle\widehat v,P^{s-1}\widehat v\rangle+o(\epsilon),
\qquad \langle\widehat v,P^{s-1}\widehat v\rangle>0.
$$
严格性来自 $\ker P^{s-1}=\ker P=\ker T$；即使 $P$ 有核也成立。也可直接用凸迹幂的支撑不等式取得同一正线性下界。

另一方面 $U_jv=0$ 给出 $A_{j,\epsilon}=A_j+\epsilon uu^*$，且 $u\in\ker A_j$。于是
$$
a_{j,\epsilon}^2=(a_j^{2s}+\epsilon^s)^{1/s}=a_j^2+O(\epsilon^s).
$$
因为 $a_j>0$，交叉标量 $a_{j,\epsilon}b_j$ 也只改动 $O(\epsilon^s)$，从而 $S_\epsilon-S=O(\epsilon^s)$。在有界集合上迹幂局部 Lipschitz，因此 $\operatorname{tr} S_\epsilon^s=\operatorname{tr}S^s+o(\epsilon)$。左、右 Gram 的非零谱相同；由上式，$\operatorname{tr}(T_\epsilon^*T_\epsilon)^s/\operatorname{tr}S_\epsilon^s$ 严格大于原比值，违背全局最大。此扰动仍在同一对 $N,N$ 输出上限中；若固定上限本来就不相等、较小行已用满，就不能使用这个论证。

## 2. 统一列宽与量词

压到相等的真实行支持 $n,n$ 后，[G05](G05-full-rectangular-dual-rank.md) 给出 $\operatorname{rank}K=n$。混合列由 G06 (2) 分解为
$$
Q_j=\binom{L_j^{-1}K}{I_n}B_j\begin{pmatrix} K^* L_j^{-1}&I_n\end{pmatrix},\qquad L_j,B_j\succ0 .
$$
故可取 $V_j=B_j^{1/2},\ U_j=L_j^{-1}KB_j^{1/2}$，都是可逆方阵。纯上列取 $(A_j^{1/2},0)$，纯下列取 $(0,B_j^{1/2})$；由 G04，非零块亦可逆。这样逐列保持整个 $Q_j$ 和标量表。每个非零列的 Gram 秩都是 $n$，故若要求保持它，就不可能用小于 $n$ 的列宽。零列可删去。

任意有限维严格反例均可先把两行补零至共同上限 $N$，在该环境取 G04 的全局极大值，并选择至多三列的实现。$\gamma>1$ 强制有混合列、$S\succ0$，故上面适用。[U01](U01-scalar-output-row.md) 或两行皆一维的初等比较排除 $n=1$。故若一般上界有反例，则存在真实等维 $2\le n\le N$、两列或三列、所有非零块是可逆 $n\times n$ 方阵、对偶交叉块可逆的严格反例。未排除纯轴列，未证明三列可进一步减至两列，也未证明此剩余情形的上界。

