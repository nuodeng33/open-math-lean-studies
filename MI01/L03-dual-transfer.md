# L03：非负梯度把下界最坏点送到上界最坏点

**范围。** 固定 $1<p<2$，$q=p/(p-1)$。对任意固定的两个有限输出上限，列数和相容列宽自由。以下是未正则化最优常数的传递，非一般三列对偶等价。经典证明，非 Lean。

## 1. 一般上界常数

沿用 [L01a](L01a-common-missing-space.md) 记号。假设

$$
0<\lambda=\min_{T\ne0}\frac{\|T\|_p^p}{\|C_p(T)\|_p^p}<1,
\qquad
\gamma_q=\max_{X\ne0}\frac{\|X\|_q^2}{\|C_q(X)\|_q^2}.
$$

两者在同一个允许的输出环境下取值。对任意非零 $X$，以同形 $Y$ 作对偶测试，逐块、再对标量表使用 Hölder：

$$
|\operatorname{tr}X^*Y|\le\langle C_q(X),C_p(Y)\rangle
\le\|C_q(X)\|_q\|C_p(Y)\|_p
\le\lambda^{-1/p}\|C_q(X)\|_q\|Y\|_p .
$$

因此 $\gamma_q\le\lambda^{-2/p}$。这一步无符号条件，是 [Audenaert §2](https://arxiv.org/html/math/0702186#S2) 的下界到上界方向并保留常数。

## 2. 何时取到该常数

令 $T$ 达到 $\lambda$，$C=C_p(T)$，$S=CC^t$，$J=S^{p/2-1}C$，$Q=TT^*$。删去零列。严格违例有 $S\succ0,S_{12}>0$。**假定该最坏点的 $J$ 逐项非负。** 因 $S^{p/2-1}$ 非对角元严格负，若某原块为零，与之同列的另一块非零，则该零槽的 $J$ 严格负。因此这里全部原块均非零。

定义 $D=Q^{p/2-1}T$（负幂在核上置零）。即对 $T$ 的奇异值取 $p-1$ 次幂。对 $\|T\|_p^p-\lambda\|C_p(T)\|_p^p$ 微分，若 $E=T_{ij}$，则

$$
D_{ij}=\lambda J_{ij}\|E\|_p^{1-p}(EE^*)^{p/2-1} E .
$$

奇异非零块亦可按 Hermitian dilation 微分。右端去掉 $\lambda J_{ij}$ 的因子有单位 Schatten $q$ 范数，故 $C_q(D)=\lambda J$。另有

$$
\|D\|_q^q=\|T\|_p^p=\lambda\|C\|_p^p,\qquad
\|J\|_q^q=\|C\|_p^p.
$$

由此 $\|D\|_q/\|C_q(D)\|_q=\lambda^{-1/p}$，与 §1 比较可知

$$
\boxed{\gamma_q=\lambda^{-2/p},\qquad D\text{ 达到上界全局极大值。}}
$$

此处未限定两列。若 $J$ 有严格负项，非零原块的范数只给 $\lambda|J_{ij}|$，零原块更只给单侧条件，不可代入上述等式。

## 3. 传递到真实支持与列宽

由 $DD^*=Q^{p-1}$，$T,D$ 有相同的总输出核和相同的聚合行支持：直接投影相同的总像即得 $\pi_i\operatorname{ran}T=\pi_i\operatorname{ran}D$。总像相同本身不保证逐块同秩。若 $J_{ij}>0$，§2 的块级 Euler 公式确实给出 $T_{ij},D_{ij}$ 同秩、同左右支持；若 $J_{ij}=0$，则 $D_{ij}=0$ 而 $T_{ij}\ne0$，不能说两块同秩。

为研究一般反例，可先把给定两行补零至相同外部上限 $N,N$，**在该统一环境重新取下界极小点，并对这个点检验 $J\ge0$**。不能把更小环境里某一张表的符号预先传给它。若检验满足，则 $D$ 为同一环境的严格上界极值。由 [U03](U03-square-output-reduction.md)，两行真实支持相等，记为 $n\le N$，$n\ge2$；压到支持后每个非零 $D_{ij}$ 满行秩，每个竖拼 $D_j$ 的秩为 $n$。且 $W=(DD^*)^{q/2-1}$ 的交叉块可逆，因为它与 [G05](G05-full-rectangular-dual-rank.md) 的上界对偶阵只差正比例。$D$ 必有混合列，否则不可能严格违反上界。

事实上原表 $T$ 的全部块也都满行秩。严格正梯度槽已由 Euler 得到。若某 $J_{1j}=0$，则 $D_{1j}=0$，$D_{2j}$ 满行秩；由逆奇异值幂映射 $T=WD$，有 $T_{1j}=W_{12}D_{2j}$，故该块也满行秩。下槽同理。每列 $D_j=Q^{p/2-1}T_j$、$T_j=W D_j$，所以二者有相同的右核和相同的列秩 $n$。分别对每列右乘酉矩阵并删掉共同零方向，可在**同一组**宽度 $n$ 上同时实现 $T,D$，保留各列左 Gram 和所有块范数；此时所有原块 $T_{ij}$ 以及所有非零 $D_{ij}$ 都是可逆方块。不要求 $Q$ 因此可逆；若有零梯度槽，[L01a](L01a-common-missing-space.md) 另给出 $Q\succ0$。

## 4. 文献边界

- [Davis，Signed](https://itsdavis.com/solved-conjectures/results/audenaert-norm-compression/signed/) 的两列对偶讨论及 [Opposite §7](https://itsdavis.com/solved-conjectures/results/audenaert-norm-compression/opposite/) 已使用 $JJ^t=S^{p-1}$、正列观察和支撑分型；本稿不为这些观察、非负梯度的基本对偶性或支撑约简主张优先权。
- [Ma，24859002 §11](https://doi.org/10.5281/zenodo.24859002) 讨论三列归约；[Ma，24859135 §§1–6](https://doi.org/10.5281/zenodo.24859135) 的两列归约仅主张 $1<p\le3/2$。一般指数的**两列**共轭等价见 Davis 的 Signed；它不是**三列**共轭等价。上述带常数的推导不借用签列结论，不排除两正列加一严格负梯度槽。
