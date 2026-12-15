# L13k-e：保留斜率的加权切线，修复大谱比端部

**结论。** 在 [勘误](L13k-erratum.md) (2′)、(3′) 下，恢复
[L13k](L13k-scalar-budget.md) §4 的**求和后**结论：实 $K\ge8$、
$(a,\sigma)$ 在 $(0,1]\times(0,1)$ 的给定紧集上，存在 $X_+>1$ 使
$X\ge X_+$ 时该稿 (6) 成立。**不恢复原逐列粗估足够的说法。**
下文是经典证明，未 Lean，不证明一般中间谱比或原问题。

## 1. 端部所需的不等式

沿用 $t=K+1,\ b=a^K,\ G_\lambda=G_t(\lambda)=(1-\lambda^t)/(1-\lambda)$，
$g=G_K(a)+\sigma b,\ m=\sigma b/g,\ E=m(1-\sigma)$。写
$$
 D=C+K E,\qquad J=1+Z=1+ag,\qquad
 \beta=Z/(1+Z),\quad H_0=G_\beta=J(1-\beta^t).
$$
$D$ 不是 L08r 的切线参数。由勘误和 $J\beta^t=abg\zeta^{-K}$，
$$
  J-D=abg t\,(\ell^2 R'(a^t)+r^2),\qquad
  H_0-D>K a\sigma m,\qquad
  \ell=1-r,\quad r=\sigma/g,\quad \zeta=a+1/g.              \tag{1}
$$
对真实列写 $\lambda_j=z_j/(1+z_j)$，
$H=\sum\pi_j G_{\lambda_j},\ b_j=G_{\lambda_j}/H,\ \sum\pi_j=1$。
先取 $\epsilon=0$，即 $\sum\pi_j/\lambda_j\le1/\beta$，所以 $H\ge H_0$。

由 L13k §4 的首个渐近等式，求和后的首项为
$$
 \begin{aligned}
 \mathscr L
 &=\sum_j\pi_j\frac{tm^2 b_j^2}{1+z_j-D b_j}
   =\frac{tm^2}{H}\sum_j\pi_j b_j f(1/\lambda_j),\\
 f(v)&=\frac{v^t-1}{1+W(v^t-1)},\qquad
               W=1-D/H\in(0,1).
 \end{aligned}\tag{2}
$$
渐近误差一致为 $o(1)$，因为勘误 (2′) 保证 $H-D$ 严格离零，
故 $\widetilde Y_j/X^t$ 在正紧区。目标是
$\mathscr L<a^{K-1}/g$，保留一致余量。

若 $a\ge1/4$，有 $t\ell^2 R'>\zeta^{-K}$：$a\ge1/2$ 时已见 L13k §2；
$1/4\le a\le1/2$ 时，$\ell,\zeta$ 均在 $\sigma=1$ 最小，
且该处
$$
 t\ell^2R'=\frac{a(K-ta+a^t)}{(1-a^t)^2}
      \ge a(K-ta)>1.
$$
末式看凹二次式的两端即可。因此 $H_0-D>ta\sigma m$ 在本段成立，
$\mathscr L\le tm^2/(H-D)<a^{K-1}/g$。

## 2. $0<a\le1/4$：不能去掉 $G_\lambda$ 权

令 $v_0=1/\beta$。下面证明
$$
 G_{1/v}\,[f(v)-f(v_0)]
       \le G_\beta f'(v_0)(v-v_0),\qquad v>1.              \tag{3}
$$
记 $x=v/v_0=\beta/\lambda,\ \lambda=1/v$，
$w=W v_0^t/(1-W)$。由 (1) 和 $D<H_0$，
$$
 \begin{aligned}
 1+w&\ge \frac{H_0-(1-\beta^t)D}{D\beta^t}
          >\frac{J-D}{J\beta^t}
          =t\zeta^K(\ell^2 R'+r^2)\\
    &\ge t\frac{R'}{1+R'}
     \ge t(1-a/\eta)
     \ge t(1-81\beta/64),\qquad \eta=K/t .                 \tag{4}
 \end{aligned}
$$
确实 $\ell+r=1$，$R'=(b-t+K/a)/(t(1-b)^2)\ge\eta/a-1>0$，
$\zeta\ge1$，且
$\beta/a\ge G_K(a)/G_t(a)\ge K/t\ge8/9$。
特别 $w>1$。

当 $v\ne v_0$ 时，(3) 两边之比恰为
$$
 \frac{G_\lambda}{G_\beta}
       \frac{G_t(x)}t\,\frac{1+w}{1+w x^t}.
$$
若 $x>1$，则 $G_\lambda\le G_\beta$，又
$G_t(x)/t\le(1+x^K)/2\le(1+x^t)/2\le(1+w x^t)/(1+w)$，
第一步为积分区间上凸函数的弦，故比值不超过 $1$。

若 $\beta<x<1$，需比值**不小于** $1$，因为右边为负。此时
$G_\lambda/G_\beta\ge1$，又
$$
 G_t(x)-t x^t\ge(1+x)(1-x^t).
$$
两边作差为 $x^2G_{t-2}(x)-(t-1-x)x^t$，
用 $G_{t-2}(x)\ge(t-2)x^{t-3}$ 即可。故只须
$$
               (1+x)\frac{G_\lambda}{G_\beta}
                     \ge \frac t{1+w}.                      \tag{5}
$$
若 $x\ge2\beta$，用 $(1+2\beta)(1-81\beta/64)\ge1$
（$0<\beta\le1/4$）和 (4)。若 $x<2\beta$，则
$\lambda>1/2$，左边至少
$2(1-2^{-t})(1-\beta^2)\ge2(1-2^{-9})15/16$，
大于 $1/(1-81/256)$。由此证明 (5)，亦证 (3)。

按 $\pi_j$ 求和 (3)，用 $f'(v_0)>0$、$\sum\pi_j/\lambda_j\le1/\beta$，得
$$
 \mathscr L\le\frac{tm^2}{H} f(v_0)
   =\frac{tm^2}{H/(1-\beta^t)-D}
   \le\frac{tm^2}{J-D}
   =\frac{a^{K-1}}g\,\frac{r^2}{\ell^2R'+r^2}
   <\frac{a^{K-1}}g .                                      \tag{6}
$$
末式只用 $R'>0,\ \ell>0$，没有改用原错误预算。

## 3. 扰动与一致性

全部参数在给定紧集，$K$ 固定。将 (3)–(5) 中的 $\beta$ 改成
$\beta_\epsilon=Z/(1+Z+\epsilon)$，并用 $H\ge G_t(\beta_\epsilon)$。
(4) 首尾之间有严格余差，故在 $a\le1/4$ 的紧集上调整 $\epsilon$ 后，
仍有 $1+w>t(1-81\beta_\epsilon/64)$；(5) 的其余证明不变。
此时 (6) 中的 $J$ 换成 $(1-\beta_\epsilon)^{-1}$，由原严格差仍足够。
$a\ge1/4$ 段也直接用紧性。由 (2) 的一致渐近误差即得所需 $X_+$。
