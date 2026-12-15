# L01c：两条正列的共同核链与连续指数限制

**范围。** 沿用 [L01a](L01a-common-missing-space.md)、[L01b](L01b-singular-Schur-inertia.md) 的未正则化下界严格全局极小点，$1<p<2$，$s=p/2$，两行真实支持维数 $m\le n$。结论同时适用于另有签列的情形，不用已报道的区间定理。仅经典证明，非 Lean。

令 $d=\dim\ker Q$，$\ker Q=\{(x,Rx):x\in\mathcal U\}$，$\mathcal U\subseteq\mathbb C^m$，$R:\mathcal U\to\mathbb C^n$ 单射，$d<m$。设存在两条正列，其原块范数比满足 $t_1=a_1/b_1<t_2=a_2/b_2$。取

$$
w=\frac1{1-s}=\frac2{2-p}>2,\qquad h=\left\lceil\frac{w-2}{2}\right\rceil,\qquad
Z=Q^{s-1}=\begin{pmatrix}Z_{11}&K\\K^*&Z_{22}\end{pmatrix}
$$

（支撑外置零）。对两正列 $i=1,2$，记

$$
\begin{aligned}
&P_i=A_i A_i^*,\quad D_i=B_i B_i^*,\quad
\alpha_i=\lambda J_{1i}a_i^{1-p},\quad
\beta_i=\lambda J_{2i}b_i^{1-p},\\
&X_i=\alpha_i P_i^{s-1},\quad Y_i=\beta_i D_i^{s-1},
\quad U_i=X_i^{-1},\quad V_i=Y_i^{-1},\quad L_i=Z_{11}-X_i.
\end{aligned}
$$

字母 $\mathcal U$ 是子空间，$U_i$ 是正定矩阵。记 $k=\operatorname{rank}(U_2-U_1)$。

**结论。** 总有 $1\le k\le m-d$。若 **$w$ 为整数，或 $U_1,U_2$ 在 Loewner 序下可比较**，则

$$
\boxed{\quad d\le h\big((m-d)+k\big)\le 2h(m-d).\quad} \tag{1}
$$

特别地，$d=m-1$ 时 $k=1$，可比较性自动成立。故在整个实指数范围 $1<p<2$，只要 $m\ge 2h+2$，就能排除 $d=m-1$ 且存在两条不同斜率正列的最坏点。这不是排除所有奇异情形，也不假定任意矩阵铅笔都单调。

## 1. 斜率、秩差与两行相反的序

写 $S^{s-1}=\left(\begin{smallmatrix}u&-c\\-c&v\end{smallmatrix}\right)$，$c>0$。两条正列满足 $ut_i>c,\ v>ct_i$。于是

$$
\frac{\alpha_i}{\beta_i}
=\frac{ut_i-c}{v-ct_i}t_i^{1-p},
\qquad
\|U_i\|_{w-1}=\frac{1}{\lambda(u-c/t_i)}.
\tag{2}
$$

第一式右端的对数导数为 $u/(ut-c)+c/(v-ct)+(1-p)/t>(2-p)/t>0$；第二式用 $(w-1)/w=s$、$\operatorname{tr}P_i^s=a_i^p$ 和 $2/w=2-p$。故 $\alpha_2/\beta_2>\alpha_1/\beta_1$ 且 $\|U_2\|_{w-1}<\|U_1\|_{w-1}$。

由 L01b，$K$ 满行秩，$L_i$ 可逆，且

$$
A_i=-L_i^{-1}K B_i,\qquad Y_i=Z_{22}-K^*L_i^{-1}K.
$$

由于 $A_i^*x=-B_i^*Rx$ 对 $x\in\mathcal U$ 成立，$B_i^*$ 单射给出 $K^*L_i^{-1}x=Rx$。再由 $K^*$ 单射，$(L_2^{-1}-L_1^{-1})\mathcal U=0$。对可逆矩阵取逆前后，差矩阵的秩不变，故

$$
1\le k=\operatorname{rank}(L_2^{-1}-L_1^{-1})\le m-d .
$$

若 $U_1,U_2$ 可比较，则 (2) 迫 $U_2\preceq U_1$，故 $X_2\succeq X_1,\ L_2\preceq L_1$。虽然 $L_i$ 可以不定，但由 L01b 二者同有 $d$ 个负特征值且无零谱。按特征值序单调性，整条有序线段的每个有序特征值都被两端同号值夹住，故处处可逆。沿线段 $L(z)=L_1+z(L_2-L_1)$ 有

$$
\tfrac{d}{dz}L(z)^{-1}=L(z)^{-1}(L_1-L_2)L(z)^{-1}\succeq0 .
$$

因此 $Y_2\preceq Y_1$，即 $V_2\succeq V_1$。当 $k=1$ 时，非零 Hermitian 秩一差本就半正或半负。

## 2. 对同一对向量的三个连续幂矩

对 $x\in\mathcal U$，核条件及正列 Euler 给

$$
 A_i^*x=-B_i^*Rx,\qquad A_i^*X_i x=-B_i^*Y_i Rx . \tag{3}
$$

第二式只用 $Z(x,Rx)=0$ 和 $Z\binom{A_i}{B_i}=\binom{X_i A_i}{Y_i B_i}$。将这两个向量等式各自及互相取内积，因 $P_i=\alpha_i^w U_i^w,\ D_i=\beta_i^w V_i^w$，得到

$$
\alpha_i^w\langle x,U_i^\theta x\rangle=
\beta_i^w\langle Rx,V_i^\theta Rx\rangle,
\qquad \theta=w-2,\ w-1,\ w. \tag{4}
$$

关键是同一 $x$ 与同一图映射 $R$ 同时用于两列。若 $x,U_i x\in\mathcal U$，把 (3) 的第二式用于 $U_i x$，并用第一式和 $B_i^*$ 单射，即得

$$
R U_i x=V_i R x. \tag{5}
$$

不假定 $\mathcal U$ 是 $U_i$ 的不变子空间。

## 3. 链条件的维数与两个端点

若 $d>h((m-d)+k)$，可在 $\mathcal U$ 中取非零 $x$ 同时满足以下线性条件：

$$
U_1^j x\in\mathcal U\quad(1\le j\le h),\qquad
(U_2-U_1)U_1^j x=0\quad(0\le j<h).
$$

第一组每步至多 $m-d$ 个条件，第二组每步至多 $k$ 个。归纳得 $U_2^j x=U_1^j x\in\mathcal U$ 对 $0\le j\le h$ 成立。由 (5)，$V_2^j Rx=V_1^j Rx=R U_1^j x$ 在**同一区间**成立。最后一步使用的是 $U_i^{h-1} x,U_i^h x\in\mathcal U$，没有假设 $U_i^{h+1}x$ 仍在其内。

将幂拆成两个至多 $h$ 的幂，得两列的 $U_i$ 在 $x$ 上、$V_i$ 在 $Rx$ 上的普通谱矩分别匹配 $0,\ldots,2h$ 阶。因 $2h-2<w-2\le2h$，(4) 的三个指数中至少一个属于 $[2h-1,2h]$。当 $w$ 为整数，可直接取 $\theta=w-2$，两侧相应普通矩都匹配，由 (4) 得两列 $\alpha_i/\beta_i$ 相同，矛盾。此时**无需可比较性**。

## 4. 非整数情形

若 $w$ 非整数，另假设 $U_i$ 可比较。选 (4) 中落在 $(2h-1,2h)$ 的 $\theta$。由正轴上的标量公式

$$
z^\theta=c_\theta\int_0^\infty t^{\theta-2h}\frac{z^{2h}}{z+t}\,dt,\qquad
c_\theta=\left(\int_0^\infty\frac{v^{\theta-2h}}{1+v}\,dv\right)^{-1}>0
$$

以及第 3 节的普通矩匹配，可比较这两列的分数矩。对每个固定 $t>0$，$z^{2h}/(z+t)$ 为次至多 $2h-1$ 的多项式加 $t^{2h}/(z+t)$。多项式矩相消；第 1 节给 $U_2\preceq U_1,\ V_2\succeq V_1$，故两个逆矩阵余项反向比较。在未拆分的分式上积分，得到

$$
\langle x,U_2^\theta x\rangle\ge\langle x,U_1^\theta x\rangle,\qquad
\langle Rx,V_2^\theta Rx\rangle\le\langle Rx,V_1^\theta Rx\rangle .
$$

这与 (4) 及 $\alpha_2/\beta_2>\alpha_1/\beta_1$ 矛盾。处理分数矩的余项技巧与 [U02 §3](U02-hermite-block-krylov.md) 相同，但这里依赖的是共同核图和正列间的相反序，不是上界极值假设。

**断点。** $w$ 非整数且 $U_2-U_1$ 不定时，普通矩匹配本身不给最后两个分数矩的相反不等式。对有相同前若干矩的不同谱测度，直接替换成非整数幂没有依据。一般铅笔也不能被默认单调，参见 [G06a](G06a-nonmonotone-pencil.md) 的独立否证；该否证不满足这里的全部共同核条件，不能用作本稿的反例。
