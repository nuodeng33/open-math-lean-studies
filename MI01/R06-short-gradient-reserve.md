# R06：短梯度行的剩余质量判据

**结论。** 固定任意 $3/2\le p<2,\ q=p/(p-1),\ \alpha=q-2$，以及 $0<\delta<1$。
对任意相容复矩形的两块行、任意有限列数的原输入 $T$，写
$C=(\|T_{ij}\|_p)$、$V=J_p(C)$，沿用
[L08l](L08l-short-row-signed.md) §1 的交换行与齐次归一：
$$
 V=\binom{a^\top}{m b^\top},\quad \|a\|_2=\|b\|_2=1,\quad
 0<m\le1,\quad h=a^\top b>0,\quad
 (VV^\top)^{\alpha/2}=\begin{pmatrix}A&k\\ k&D\end{pmatrix}.
$$
写 $\mathcal U=\{i:a_i<0\}$、$n_-=\sum_{b_i<0}|a_i b_i|/h$，
$\mu_i=-Aa_i/(kmb_i)$ 在 $\mathcal U$ 上，其他位置 $\mu_i=0$。
由 $C=J_q(V)\ge0$，在 $\mathcal U$ 必有 $b_i>0$ 且 $0<\mu_i\le1$。
有仅依赖 $p,\delta$ 的 $\varepsilon>0$，使
$$
 \boxed{\qquad m^\alpha(1+n_-)\le\varepsilon,\qquad
 d-h^2\ge\delta,\quad d:=\sum b_i^2(1-\mu_i)^2
 \quad\Longrightarrow\quad \|T\|_p\ge\|C\|_p .\qquad}                 \tag{1}
$$
不要求 $h$ 小、列数或块维有界、槽非零及谱隙。若 $h=0$ 或整行消失，
原比较逐行成立，毋须定义这些参数。注意 (1) 中的余弦是**真梯度表**的，
不是原表的。与 [R05](R05-cancelled-kernel.md) 不同，(1) 直接针对任意输入。
经典推导，未 Lean。

特别地，固定任意 $0<c_1<c_2<1$，若 $h\in[c_1,c_2]$ 且长行梯度非负，
则原下界对所有足够小的 $m$ 都成立，短行负槽数量和质量不限：
此时 $d=1,\ n_-\le1/h$。允许同时有长行负槽时，下面给出未决部分的方向集中条件。

## 1. 两种短行亏量的合并

反设有 (1) 的违例序列，使 $m^\alpha(1+n_-)\to0$、$d-h^2\ge\delta$。
取子列，若 $h\to0$，由 [L08m](L08m-subcritical-cancellation.md) (1)
直接排除。故只需处理 $h\ge h_0>0$。此时有
$$
       r=\sqrt{1-h^2}\ge\sqrt\delta,\qquad n_-\le h_0^{-1},
       \qquad m\to0,\qquad \xi=mh\asymp m .
$$
下文常数允许依赖 $p,\delta,h_0$。这一情形只使用 L08l 的测试，不用 L08m 的截断。
沿用 L08l (2)–(6) 所有记号，特别是 $Y_0\succeq0$、$Y=Y^*$、
$S=\sum a_i^2 X_i\succeq0$、$Z^2=\sum b_i^2 Y_iY_i^*-h^2Y^2$，
以及
$$
 E,\ E_0,\ R_X,\ R,\ R_b=\sum b_i^2 k_S(Y_i),\quad
 R'=R+m^2R_b,\quad P=E_0+\xi^2(R_X+R').
$$
其中 $k_S(N)=\mathfrak D(NN^*,S^2)$ 是迹 $q/2$ 次幂的一阶余差，
$\mathfrak D$ 记号见 [L10](L10-signed-projection.md) (2)。
取 $G=k_{Z/r}$，定义
$$
 J_C=\sum b_i^2 G(Y_i),\quad
 \mathcal J=J_C-h^2G(Y),\quad
 d_i=b_i^2(1-\mu_i)^2,\qquad D_0=\sum d_i k_S(Y_i).
$$
我们要替代的是 L08l (7) 的**后半**：不能在此把 $h^2 R_b$ 当小项。

先注意 L10 (4) 也有另一方向的带系数版本：对正半定 $B_1,B_2,B_3$ 及 $\eta>0$，
$$
 \mathfrak D(B_1,B_3)\le (1+\eta)\mathfrak D(B_2,B_3)
                                  +C_\eta\mathfrak D(B_1,B_2).     \tag{2}
$$
事实上该文 (5) 后证明所得混合项上界是
$C(\sqrt{d_1 d_2}+d_1^{1/s}d_2^{(s-1)/s})$，
其中 $s=q/2,\ d_1=\mathfrak D(B_1,B_2),\ d_2=\mathfrak D(B_2,B_3)$；
改用 Young 把小系数给 $d_2$ 即可。(2) 非小系数项内两变量可互换，因 L10 (3)。
于是
$$
 d G(S)\le(1+\eta)J_C+C_\eta D_0,\qquad
 G(Y)\le(1+\eta)G(S)+C_\eta k_S(Y).
$$
第一式取 $B_1=S^2,\ B_2=Y_iY_i^*,\ B_3=Z^2/r^2$，用 $0\le d_i\le b_i^2$ 求和；
第二式取 $B_1=YY^*,B_2=S^2$。因 $d-h^2\ge\delta,\ d\le1$，
取 $\eta$ 充分小有 $(1+\eta)^2h^2/d\le1-\delta/2$。又 $k_S(Y)\le b_S(Y)\lesssim R'$，
而 L10 (3) 的平方距离比较给 $R_b\lesssim J_C+G(S)\lesssim_\delta J_C+D_0$。故
$$
                    \mathcal J\ge c_\delta R_b-C_\delta(D_0+R'). \tag{3}
$$
式中常数亦可依赖 $p,h_0$。关键是保留 $d-h^2$，而非只用 $d$。

## 2. 回到带符号对偶

说明所引用的 L08l 各步在这里的精确适用性。该文 §§1–2 和 (8) 的估计
只需 $r\asymp1$、$D\asymp m^\alpha$、$m^\alpha(1+n_-)^2\to0$；
第二式由 [L08k](L08k-dominant-row.md) (4) 得到。
具体地，负上槽仍有 $\sum_{\mathcal U}|\rho_i|\lesssim m^2$，
$w=\sum_{\mathcal P}\rho_i$ 有界，故 (5) 的权偏移不变；(6) 的三线误差
含 $(m^\alpha w^2)^{\alpha/q}=o(1)$。
Gram 梯度余差第一项以 $m^\alpha\operatorname{tr}|B_\perp|^\alpha U^*U=o(P)$
配 $O(\xi^2m^2 m^\alpha (R_b+R))=o(P)$；
第二项以 $\xi^2(R_b+R)\lesssim P/m^2$ 及 $\xi^2R'\le P$ 给 $O(m^{\alpha/2}P)$。
(8) 中仅用 $\sum_{\mathcal U}a_i^2\lesssim \xi^2m^2$。
L08l (7) 第一段至取两下界比例之前，同样只用上述条件，故恒等项
$$
       B_0=m^q[r^\alpha R_b-k_{rS}(Z)]
          =m^q r^\alpha(\mathcal J+h^2 k_S(Y))
$$
满足 $B_0\ge-o(P)$。亦可直接看该文 (7) 前半的负误差
$C\xi^2m^\alpha[R'+(R_b+R)^{\alpha/q}w^{\alpha/q}(R')^{2/q}]$
是 $O((m^\alpha+m^{\alpha^2/q})P)$。**没有使用该文 (7) 后半的 $J_b$ 估计**。

合并此下界和 (3)，取 (3) 所给下界的比例
$\zeta \xi^2m^2/(m^q r^\alpha)=O(\zeta m^{2-\alpha})=o(1)$，余下比例给 $-o(P)$。
由 $\xi^2 m^2 R'=o(P)$，得到对每个固定 $\zeta>0$，
$$
                 B_0\ge \zeta\xi^2m^2(c_\delta R_b-C_\delta D_0)-o(P).      \tag{4}
$$
L08l (9) 将 $\xi^2m^2J_b$ 换成 (4)，其余 §4–5 在 $h\ge h_0$ 不变：
常列交叉的 $O(\sqrt{mw} P)$、稀列质量至多 $m$、带符号均值的
$g\,O(\sqrt{E_0 R'}/h)=O(mP)$ 均仍可忽略。负上槽的三个系数相加仍为
$\xi^2m^2 b_i^2((1-\mu_i)^2-\eta'\mu_i^2+O(m^\alpha))$，其中 $\eta'>0$
来自 L08l (8)。故其对偶差满足
$$
 \Psi\ge c[E_0+\xi^2(R_X+R)]
   +\xi^2m^2\{(1-C_\delta\zeta)D_0+(c_\delta\zeta-\eta')R_b\}
   -o_{\zeta,\eta'}(P).
$$
先取小的固定 $\zeta$，再取 $0<\eta'<c_\delta\zeta/2$，得到 $\Psi\ge0$。
由 L08l (3) 的带符号 Young 配对即得 (1)，矛盾。

## 3. 未决窗口的精确形状

令 $\widetilde b_i=b_i$ 若 $a_i\ge0$，否则置零。直接展开平方得
$$
 d-h^2=\|\widetilde b-ha\|_2^2
       +2h\sum_{\mathcal U}|a_i b_i|
       +\sum_{\mathcal U} b_i^2(1-\mu_i)^2\ge0.                  \tag{5}
$$
所以固定指数、$m\to0$ 且 $m^\alpha(1+n_-)\to0$ 的任何严格违例序列均须
$d-h^2\to0$。特别若 $h\in[c_1,c_2]\Subset(0,1)$，
则 $\sum_{\mathcal U} b_i^2=1-h^2+o(1)$，
$\sum_{\mathcal U} b_i^2(1-\mu_i)^2\to0$，且非负上槽部分在归一化
$\ell^2$ 意义下趋于同一射线；这里不要求每个极轻列的斜率趋同。
若仅一条长行负列，则 $\mu_i\to1$，即该列原上槽
$C_{1i}/(k m b_i)\to0$。这是必要条件而非真实反例。

在 R05 的归一化中，$V V^\top$ 除一公共尺度等于
$h_*h_*^\top+\sigma^2 w_*w_*^\top$，$h_*=(u,v),\,w_*=(v,-u)$。
若 $v/\sigma\in[c,C]\Subset(0,\infty)$ 且 $b_{\rm eig}\to0$，
其中 $b_{\rm eig}$ 是 R05 的最小最大特征值比，则本稿的
$m=\sqrt{(v^2+\sigma^2u^2)/(u^2+\sigma^2v^2)}\to0$，
$h=uv(1-\sigma^2)/\sqrt{(v^2+\sigma^2u^2)(u^2+\sigma^2v^2)}$
落于 $(0,1)$ 内的紧集。故上述结论尤其适用于该段的实际极值。
未排除 (5) 右边三项同时退化或一般临界下负抵消。

