# L01a：未正则化下界极小点的共同缺失空间与最小秩排除

**范围。** 固定 $1<p<2$，$s=p/2$。固定两块行的有限维输出空间，列数和各列宽可任取有限值。以 [L01](L01-positive-signed-span.md) 的极小问题直接取 $\varepsilon=0$，不将正则化点的秩结论传到极限。以下是必要条件的经典证明，非 Lean，非一般 MI-01 解答。

## 1. 设定与结论

记 $F_j=(A_j;B_j)$ 为竖拼列，$T=[F_1\ \cdots\ F_N]$，$Q=TT^*$，$c_j=(a_j,b_j)^t=(\|A_j\|_p,\|B_j\|_p)^t$，$C=[c_1\ \cdots\ c_N]$，$S=CC^t$。假设存在下界严格违例。由 L01 §2 的紧性与三列归约（未正则化也成立），最小值

$$
\lambda=\min_{T\ne0}\frac{\operatorname{tr}Q^s}{\operatorname{tr}S^s}<1
$$

取得。以下对**任一达到该严格极小值的表**论证，不要求原表的每个列宽可固定不变，也不要求恰三列。删去全零列、压到各自聚合行支持，记真实维数为 $m,n$；所有变分可补零回原空间。由 L01 §2，$S\succ0,\ S_{12}>0$，且 $Q_{11},Q_{22}\succ0$。令

$$
Z=Q^{s-1}\ \text{（只在支持上取负幂，核上置零）},\qquad
J=S^{s-1} C,\qquad
S^{s-1}=\begin{pmatrix}u&-h\\-h&v\end{pmatrix},\quad h>0 .
$$

$J$ 两项均正的列称正列；一项非正的列称签列，按该项所在行分为上签、下签。非零列 $c_j^tJ_j>0$，且 $(JJ^t)_{12}=(S^{p-1})_{12}>0$，故至少有一正列。严格正的 $J_{ij}$ 对应的块非零。

记 $\mathcal N=\ker Q,\ r=\dim\mathcal N,\ U=\pi_1\mathcal N,\ V=\pi_2\mathcal N$，其中 $\pi_i$ 是坐标投影。两投影限制在 $\mathcal N$ 上都单射：若 $(0,y)\in\mathcal N$，则 $y^*Q_{22}y=0$，故 $y=0$，另一侧同理。因此 $\dim U=\dim V=r$。结论为：

1. 每个正列的两块都满行秩。
2. 每条上签列均有 $\operatorname{ran}B_\sigma=V^\perp$、$\operatorname{ran}A_\sigma\subseteq U^\perp$。任一正列与任一签列联合张满 $\operatorname{supp}Q$，并非无条件张满整个外部行空间。下签对换两行。若某项 $J_{ij}=0$，则 $Q\succ0$。
3. $\operatorname{rank} Q\ge\max(m,n)+1$。当较小行维数为一时，严格极小点必有 $Q\succ0$。

## 2. 在总支持内加一条输入坐标

向列 $j$ 的输入增加一个零坐标，再在该坐标填 $\sqrt{\delta}\,w$，其中 $w=(x,y)\in\operatorname{supp}Q$ 固定。分子变化是 $O(\delta)$：$Q+\delta ww^*$ 的支持不变，在此支持上 $Q$ 正定。若 $A_j\ne0$，令 $P=A_jA_j^*$，$\Pi_P$ 为到 $\ker P$ 的正交投影，则

$$
\operatorname{tr}(P+\delta xx^*)^s
=\operatorname{tr}P^s+\delta^s\|\Pi_P x\|^{2s}+O(\delta).
$$

理由：原有正特征值各只移动 $O(\delta)$；新正特征值至多一个。若 $b=\|\Pi_P x\|>0$，在 $\operatorname{supp}P\oplus\mathbb C\Pi_Px$ 上分块，令 $x_0$ 是第一分量。由 Schur 补，新小根 $\xi=O(\delta)$ 满足

$$
\xi=\delta b^2-\delta^2 b^2 x_0^*(P|_{\operatorname{supp}P}+\delta x_0x_0^*-\xi I)^{-1}x_0
=\delta b^2+O(\delta^2).
$$

若 $b=0$ 则无新根。对非零下块同理。因此在两槽都非零时，

$$
\Delta a_j=\tfrac1p a_j^{1-p}\delta^s\|\Pi_P x\|^{2s}+O(\delta),\qquad
\Delta b_j=\tfrac1p b_j^{1-p}\delta^s\|\Pi_{B_jB_j^*}y\|^{2s}+O(\delta).
$$

因 $S\succ0$，$\Psi(C)=\operatorname{tr}S^s$ 在当前实表附近光滑，故

$$
\Delta\Psi=p(J_{1j}\Delta a_j+J_{2j}\Delta b_j)+O(\delta^{2s}).
$$

对正列，两槽范数增量均非负，另一槽不会抵消正增量。$\pi_i(\operatorname{supp}Q)$ 是各自的整个行空间（否则有非零纯行向量在 $\ker Q$）。若上块不满行秩，选 $w$ 使 $\Pi_P x\ne0$，得分母严格增加一个正的 $\delta^s$ 主项，与 $\operatorname{tr}Q^s-\lambda\Psi$ 在此极小矛盾。下块同理。

对上签列 $J_{2\sigma}>0$，取 $w=(0,y)$、$y\in V^\perp$；此时 $w\perp\mathcal N$，上槽**完全不变**，即使上槽本来为零也无需对它求导。故 $V^\perp\subseteq\operatorname{ran}B_\sigma$。若 $J_{1\sigma}=0$，则 $A_\sigma$ 非零（$h>0$）；可选任意 $w\in\operatorname{supp}Q$，上槽的一阶贡献为零，二阶余量 $O(\delta^{2s})=o(\delta^s)$。此时 $B_\sigma$ 满行秩。

## 3. 精确张成与共同缺失空间

尽管 $Q$ 可能奇异，$T\mapsto\operatorname{tr}(TT^*)^s$ 作为矩阵 $T$ 的函数在 $p>1$ 时可微，梯度为 $p ZT$，可由 Hermitian dilation 的 $|x|^p$ 导数得到。这里没有对奇异 $Q$ 直接使用负幂切平面。且 $Z_{11},Z_{22}\succ0$，因为 $\ker Z=\mathcal N$ 不含非零纯行向量。

对上槽非零的列，令 $P_j=A_jA_j^*$、$\alpha_j=\lambda J_{1j}a_j^{1-p}$，写 $L_j=Z_{11}-\alpha_j P_j^{s-1}$，依旧在核上置零。按 L01 §3 的矩阵 Euler 方程，$L_j A_j=-Z_{12}B_j$。取一正列 $+$、一上签列 $\sigma$。若 $A_\sigma\ne0$，则 $L_\sigma\succ0$ 且 $L_\sigma-L_+\succ0$，因为 $\alpha_\sigma\le0$ 而 $P_+\succ0,\alpha_+>0$。令 $D=-L_\sigma^{-1}Z_{12}$，得

$$
\begin{pmatrix}I&-D\\0&I\end{pmatrix}[F_+\ F_\sigma]
=\begin{pmatrix}L_\sigma^{-1}(L_\sigma-L_+)A_+&0\\ B_+&B_\sigma\end{pmatrix}.
$$

第一块行的左块满行秩，故右侧秩**至少**为 $m+\operatorname{rank} B_\sigma$（将第一组列投到第一行，再加第二组纯下列）。若 $A_\sigma=0$，直接对未消元的分块三角阵用同一论证，不调用零槽 Euler。于是

$$
m+n-r=\operatorname{rank}Q
\ge\operatorname{rank}[F_+\ F_\sigma]
\ge m+\operatorname{rank}B_\sigma
\ge m+n-r.
$$

所有不等式取等。由 §2 的包含关系，$\operatorname{ran}B_\sigma=V^\perp$。又对 $(x,y)\in\mathcal N$ 有 $A_\sigma^*x=-B_\sigma^*y=0$，所以 $\operatorname{ran}A_\sigma\subseteq U^\perp$。交换行得下签列的对称结论。特别地，若 $J_{1\sigma}=0$，§2 已给出 $B_\sigma$ 满行秩，从而 $r=0$；下签同理。

## 4. 排除最小聚合秩：图的等距刚性

设 $m\le n$，反设 $\operatorname{rank}Q=n$，即 $r=m$。由投影单射，$\mathcal N=\{(x,Rx):x\in\mathbb C^m\}$，其中 $R$ 满列秩、$\operatorname{ran}R=V$。于是每列均满足 $A_j=-R^* B_j$。上签必为 $A_\sigma=0$、下块支持在 $V^\perp$；下签因须有非零上块而不可能存在。若无签列，下面会直接得到 $S$ 秩一。

固定一正列，暂略列号，写 $P=AA^*\succ0,\ D=BB^*\succ0,\ \alpha=\lambda J_1 a^{1-p},\ \beta=\lambda J_2 b^{1-p}$，二系数皆正。由两槽 Euler，

$$
ZF=\operatorname{diag}(\alpha P^{s-1},\beta D^{s-1})F.
$$

左乘任一核向量的伴随，取伴随并用 $A=-R^*B$，由 $B^*$ 单射得

$$
D^{s-1}R=R\big((\alpha/\beta)P^{s-1}\big).
$$

两端作用的方阵都正定；对两谱的并集以多项式插值函数 $x\mapsto x^{1/(s-1)}$，逐次使用 intertwining 即得 $DR=R(\alpha/\beta)^{1/(s-1)}P$。因 $R^*DR=P$，

$$
R^*R=(\alpha/\beta)^{1/(1-s)} I_m.
$$

故 $R=\rho U_0$，$\rho>0$、$U_0$ 为从第一行到 $V$ 的酉同构；而 $D$ 保持 $V$，故也保持 $V^\perp$。所有正列共用 $\alpha/\beta$。令 $t=a/b$，则

$$
\alpha/\beta=\frac{ut-h}{v-ht}\,t^{1-p}.
$$

在 $ut-h>0,\ v-ht>0$ 的区间，对数导数为 $u/(ut-h)+h/(v-ht)+(1-p)/t>(2-p)/t>0$，所以所有正列的 $a/b$ 相同。对应的总 Gram 已满足 [Ma 的配对行轴条件](https://doi.org/10.5281/zenodo.24859002)；以下不调用该稿结论，直接收尾。

## 5. 不依赖已有区间或配对定理的收尾

对正列将 $B_j$ 投影至 $V,V^\perp$ 后的 Schatten $p$ 范数记作 $x_j,d_j$。因 $B_jB_j^*$ 在该分解下块对角，有 $a_j=\rho x_j$、$b_j^p=x_j^p+d_j^p$；因此所有正列的 $a_j,b_j,x_j,d_j$ 四元组两两成比例。令 $a,b,x,d$ 分别是这四组数在正列上的欧氏范数，$e^2=\sum_\sigma b_\sigma^2$。于是 $b^p=x^p+d^p$，$C$ 的行 Gram 等于

$$
C_0C_0^t,\qquad C_0=\begin{pmatrix}a&0\\b&e\end{pmatrix}.
$$

因 $S\succ0$，$a,b,e>0$。总 Gram 在第一行加 $V$ 与 $V^\perp$ 间没有交叉；前一部分是 $\binom{-R^*}{I_V}$ 夹乘各 $V$ 上下块 Gram 之和，而该竖阵的右 Gram 为 $(1+\rho^2)I_V$。分别对两部分用 PSD 上 Schatten $s$ 的反三角得

$$
\operatorname{tr} Q^s\ \ge (a^2+x^2)^s+(d^2+e^2)^s. \tag{1}
$$

给定 $a,e$，写 $\chi(L)=(\ell_+^s+\ell_-^s)^{1/s}$，其中 $\ell_++\ell_-=L,\ \ell_+\ell_-=a^2 e^2$。对 $L>2ae$，令 $y=(\ell_-/\ell_+)^s\in(0,1)$，则

$$
\chi'(L)=(1+y)^{1/s-1}\frac{1-y}{1-y^{1/s}}\le1.
$$

理由是 $z\mapsto1-y^z-(1-y)(1+y)^{z-1}$ 在 $[1,2]$ 凹且两端为零，取 $z=1/s$。从 $L=a^2+e^2$ 积分到 $L=a^2+e^2+b^2$（重根起点用连续性），再对两个向量 $(a^p,x^p)$、$(e^p,d^p)$ 使用 $\ell_{1/s}$ 三角不等式，得

$$
\begin{aligned}
\|C\|_p^p
&\le\big((a^p+e^p)^{1/s}+b^2\big)^s
=\|(a^p+e^p,x^p+d^p)\|_{1/s}\\
&\le \|(a^p,x^p)\|_{1/s}+\|(e^p,d^p)\|_{1/s}
=(a^2+x^2)^s+(e^2+d^2)^s
\le\operatorname{tr}Q^s .
\end{aligned}
$$

这与严格违例矛盾，故 $\operatorname{rank}Q\ge n+1$。$m>n$ 时先互换两行，结论为 $\operatorname{rank}Q\ge\max(m,n)+1$。

## 6. 边界及复现

- 分块三角消元本身只给秩的下界，须与 $\operatorname{rank}Q$ 和 $V^\perp$ 的维数合用。不能凭正列或单个正槽便断言奇异总 Gram 满秩。上签的零块不服从普通 Euler 方程。
- $0<r<\min(m,n)$ 时，$\mathcal N$ 只是 $U\to V$ 的图，不可将 $A_j=-R^* B_j$ 用于整个行空间；§4 的负幂 intertwining 也不能直接投影，除非另证边际约化 $U,V$。这里尚未排除这部分情形。
- [精确诊断](check_l01a.py) 只验证共同核、消元秩边界和标量收尾的有限算例，不是全题证书。原文 [Ma 的三列归约与配对结论](https://doi.org/10.5281/zenodo.24859002) 见 §§7–8、11；本稿只独立推导必要结构，不作首创声明。
