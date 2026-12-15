# L01d：一条上签列使共同核链只损失一组维数

**结论。** 在 [L01c](L01c-common-kernel-chain.md) 的未正则化严格全局极小点，沿用其记号，$m\le n$，设有两条不同斜率的正列 $1,2$，且另有一条上签列 $\sigma$（$J_{1\sigma}\le0$）。不论上签块 $A_\sigma$ 为零与否，若 $w=2/(2-p)$ 是整数或 $U_1,U_2$ 在 Loewner 序下可比较，则
$$
 \boxed{\quad d\le h(m-d),\qquad h=\lceil(w-2)/2\rceil .\quad} \tag{1}
$$
特别地，若 $d=m-1$，由 L01c 的秩一可比较性，**对每个实数 $1<p<2$**，当 $m\ge h+2$ 时该情形均被排除。这里 $d=\dim\ker Q$；只是必要条件，不是完整下界。经典证明，非 Lean。

## 1. 一步链的自动重合

写 $\mathcal U=\pi_1\ker Q,\ \mathcal V=\pi_2\ker Q$。关键是对任意 $x$ 有
$$
 x\in\mathcal U,\quad y=U_1x\in\mathcal U
 \quad\Longrightarrow\quad U_2x=y. \tag{2}
$$
由 [L01b](L01b-singular-Schur-inertia.md)，正列 $A_i=-L_i^{-1}K B_i$，两槽均满行秩。对任意输入 $z$，核图关系给出
$$
 A_i z\in\mathcal U^\perp\quad\Longleftrightarrow\quad B_i z\in\mathcal V^\perp.
$$
故
$$
 L_i\mathcal U^\perp=K\mathcal V^\perp\qquad(i=1,2).
 \tag{3}
$$
这里和下文均指线性映射的像，不是矩阵压缩。由 L01c §1，
$$
 (L_2^{-1}-L_1^{-1})\mathcal U=0. \tag{4}
$$
因此只需证明 $L_1y\in\mathcal U$；那样 (4) 给 $L_2y=L_1y$，即 $X_2 y=X_1 y=x$。

**上签块非零。** 令 $X_\sigma=\alpha_\sigma (A_\sigma A_\sigma^*)^{s-1}$ 在核上为零，$L_\sigma=Z_{11}-X_\sigma$。由 [L01a](L01a-common-missing-space.md)、L01b，
$\operatorname{ran} A_\sigma=\mathcal U^\perp$、$\operatorname{ran} B_\sigma=\mathcal V^\perp$ 以及 $L_\sigma A_\sigma=-K B_\sigma$。所以 $X_\sigma\mathcal U=0$，且 $L_\sigma\mathcal U^\perp=K\mathcal V^\perp$。由 $X_\sigma\preceq0,\ X_1\succ0$，自伴阵
$$
 D=L_\sigma-L_1=X_1-X_\sigma\succ0
$$
可逆。因 (3)，$D\mathcal U^\perp\subseteq L_1\mathcal U^\perp$；两边维数同为 $m-d$，故取等。现在 $Dy=X_1y=x\in\mathcal U$，自伴性给 $y\perp D\mathcal U^\perp=L_1\mathcal U^\perp$，即 $L_1y\in\mathcal U$。

**上签块为零。** 只用下槽 Euler：
$Z_{22}B_\sigma=\beta_\sigma(B_\sigma B_\sigma^*)^{s-1}B_\sigma$。
因 $\operatorname{ran} B_\sigma=\mathcal V^\perp$，自伴阵 $Z_{22}$ 保持 $\mathcal V^\perp$ 和 $\mathcal V$。由 $Z(x,Rx)=0$ 知 $K^*\mathcal U\subseteq\mathcal V$，故 $K\mathcal V^\perp\subseteq\mathcal U^\perp$。再用 (3) 及自伴性得 $L_1\mathcal U\subseteq\mathcal U$。这一步没有在零上槽使用普通 Euler。

## 2. 维数与分数幂

若 $d>h(m-d)$，可取非零 $x\in\mathcal U$，使 $U_1^j x\in\mathcal U$ 对 $1\le j\le h$ 都成立，因为每步至多增加 $m-d$ 个线性条件。逐步应用 (2)，得 $U_2^j x=U_1^j x$ 对 $0\le j\le h$ 都成立。由 L01c 式 (5)，相应 $V_i^j Rx=R U_i^j x$ 也在同一区间内成立。故两列两侧在相应向量上的普通谱矩分别匹配到 $2h$ 阶。

若 $w$ 为整数，直接在 L01c 式 (4) 取 $\theta=w-2$ 即与异斜率矛盾。若 $w$ 非整数而 $U_i$ 可比较，L01c §4 的分数幂余项比较同样适用，仍得矛盾。于是 (1) 成立。若 $w$ 非整数且差不定，(2) 仍给链的重合，但本证明没有提供最后的分数矩比较。

**依赖与边界。** 零上签的约化由下界路线提出；非零上签通过差阵 $D$ 的正定性得到相同的链。若签槽位于另一行，适用前须先交换两行并确认新的第一行满足 $m\le n$，例如 [L04](L04-unused-output-axis.md) 的共同输出上限、另一整行梯度严格为正的情形。若没有上签列，不主张 (2) 由 (3) 单独推出。
