# L08r-c：任意两列角、全部实参数的纯向量 Jacobi 切线

**结论与界限。** 沿用 [L08r](L08r-jacobi-remainder.md) 的 Jacobi 概率 $\nu$、$f_y(s)=(1+(y^t-1)s/t)^{-1}$、差商记号，$t>1,\ K=t-1,\ \theta=1/t,\ \eta=1-\theta$ 为实数。任意
$$
 0<\beta,\lambda<1,\quad D<1,\quad
 p^t=1-D(1-\beta^t),\quad r^t=1-D(1-\lambda^t),\quad
 \varphi=\frac{[\lambda,\beta]z^t}{G_t(\beta)},\qquad
 G_t(z)=\frac{1-z^t}{1-z}
$$
都满足
$$
 \lambda\left|\int (1-\varphi f_r) f_p\,d\nu\right|^2
  <(r-\lambda)\int s(1-\lambda\varphi^2 f_r) f_p^2\,d\nu .
 \tag{1}
$$
这里 $p$ 是正数 $p_*$，不是 Schatten 指数。这把 [L08rb](L08rb-jacobi-pure-anchor.md) §2 从 $D\le0$ 推到 $D<1$，含 $p<1$，允许 $\lambda=\beta$。L08rb §1 已处理 $\beta=0$。本稿处理的是**纯** $f_p$，不把 L08r (7) 中含另一极点的实际向量当成已证，也不主张原题已解。以下为经典证明，未 Lean。

## 1. 一条倒数割线的严格凹性

对 $c>0,\ 0<s<1$ 记
$$
 a=s^\theta,\quad b=(s+c(1-s))^\theta,\quad
 F_c(s)=a+\frac{(1-a)^2}{b-a}.
$$
则 $F_1\equiv1$，而 $c\ne1$ 时 $F_c''<0$。更精确地，
$-F_c''/(c-1)^2$ 在 $c=1$ 连续延拓，且处处严格正。

**证明。** 设 $z=(1-a)/(b-a)$，则 $F_c=(1-z)^2 a-z^2 b+2z$，右侧对 $z$ 的一阶导数为零。直接微分有
$$
 F_c''=(1-z)^2a''-z^2 b''+
             \frac{2[(1-z)a'+z b']^2}{b-a}.
$$
暂设 $c\ne1$。记
$$
 y=b/a>1,\qquad M=-\frac{z b'}{(1-z)a'}
   =y^{-K}\frac{G_t(b)}{G_t(a)}=\frac{G_t(1/b)}{G_t(1/a)}.
$$
第二式由 $1-b^t=(1-c)(1-a^t)$ 而来；$y^{-K}\le M\le1$，因为 $G_t$ 递增。用 $a''=-K(a')^2/a$ 及 $b''=-K(b')^2/b$ 得
$$
 -F_c''=\frac{2(1-z)^2(a')^2}{b-a}
       \left\{\frac K2(y-1)(1-M^2/y)-(1-M)^2\right\}.
 \tag{2}
$$
在 $0\le M\le1$，$(1-M)^2/(1-M^2/y)$ 不增，故只须取 $M=y^{-K}$。写 $x=1/y$，由 Cauchy–Schwarz
$$
 (1-x^K)^2=K^2\left(\int_x^1 v^K v^{-1}\,dv\right)^2
   \le\frac{K^2}{2K+1}(1/x-1)(1-x^{2K+1})
   <\frac K2(y-1)(1-x^{2K+1}).
$$
这就证明了 (2) 的大括号严格正。$c\to1$ 时，$a<1,\ b\to1$，且
$(1-z)/(c-1)\to\theta(1-s)/(1-a)>0$；大括号的极限仍严格正，故给出所述延拓。

## 2. 把两个 Jacobi 积分化为同一个切线余量

由 L08rb §1 的 Möbius 变元，只须证明
$$
 \mathscr D=(Y-\lambda B)\int s(f_B-\lambda\varphi^2 f_Y)\,d\nu
             -\lambda\left(\int(f_B-\varphi f_Y)\,d\nu\right)^2>0,
 \qquad B=1/p,\quad Y=r/p.
$$
记
$$
 x=B^t,\quad L=\frac{\lambda-\beta}{1-\beta},\quad w=1-L,\quad
 e=\frac{\lambda^t-\beta^t}{1-\beta^t},\quad R=Y-\lambda B>0,\quad
 d(z)=1-z+\theta(z^t-1).
$$
有 $Y^t=1+e(x-1)$、$\varphi=e/L$（重合取极限）。暂设 $x\ne1,\lambda\ne\beta$。由 L08rb §1 的两个一次积分，
$$
 \begin{aligned}
 \frac{L^2(1-x)^2}{t^2}\mathscr D
 &=R[L^2d(B)-\lambda d(Y)]-\lambda[L(1-B)-(1-Y)]^2\\
 &=R\{\lambda(1-\lambda)+\theta(L^2-\lambda e)(x-1)
             -w^2[\lambda(1-\beta B)^2/R+\beta^2(B-1)]\}.
 \end{aligned}\tag{3}
$$
这里用 $L(1-B)-(1-Y)=R-w(1-\beta B)$ 和 $L+\beta w=\lambda$。

取 $s_0=\beta^t,\ s=s_0 x,\ c=(\lambda^{-t}-1)/(\beta^{-t}-1)$。
$D<1$ 保证 $p>\beta$，故 $0<s<1$。此时 $a=\beta B,\ b=\beta Y/\lambda$，于是 (3) 中方括号等于 $\beta(F_c(s)-\beta)$。其余项是 $x$ 的仿射函数；因 (3) 左侧在 $x=1$ 至少二阶零（两个积分在该点光滑），故
$$
 \frac{L^2(1-x)^2}{t^2}\mathscr D=
 R w^2\beta\{F_c(s_0)+F_c'(s_0)(s-s_0)-F_c(s)\}.
 \tag{4}
$$
由 §1 严格凹性，式 (4) 推出所需结论。

**合流。** 为免以严格不等式直接取极限，注意 (4) 给出
$$
 \mathscr D=t^2 R w^2\beta s_0^2
  \left(\frac{c-1}{L}\right)^2
  \int_0^1(1-v)\,
   \frac{-F_c''(s_0+v(s-s_0))}{(c-1)^2}\,dv .
$$
当 $\lambda\to\beta$ 时 $(c-1)/L\to-t(1-\beta)/[\beta(1-\beta^t)]\ne0$。由 (2) 后的连续正延拓，该公式在 $\lambda=\beta$ 或 $x=1$ 乃至两者同时发生仍给严格正值。这样证得 (1)。
