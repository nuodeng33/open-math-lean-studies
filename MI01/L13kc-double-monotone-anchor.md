# L13k-c：改变锚列而不改预算的双向单调转移

**结论。** 沿用 [L08r](L08r-jacobi-remainder.md) 的概率测度 $\nu$、$f_v(s)=(1+(v^t-1)s/t)^{-1}$，$\mathbb E$ 表示按 $\nu$ 取均值。本稿证一条独立的 Jacobi 特殊向量充分判据。与 [L13kb](L13kb-monotone-transfer.md) §1 不同，这里允许原 $r<1$，也允许 $x$ 比原纯锚点更集中。配合 [L13kd](L13kd-reciprocal-half.md) 的权估计用于**整个 $0<X\le1$**，不改变实际列分配。未声称 $X>1$、全角或原题已解决。以下是经典证明，未 Lean。

取实 $t\ge9,\ K=t-1,\ \theta=1/t,\ \eta=K/t$。记
$$
 G_t(z)=\frac{1-z^t}{1-z},\quad
 \Omega(z)=zG_t'(z)/G_t(z),\quad
 0<\beta\le\frac{t}{1+t},\quad b_0=\Omega(\beta)/K,\quad
 D\le\min(1/5,b_0).
$$
这里 $D$ 可以是任意大的负数，$0<b_0\le1/2$（见 §2）。对 $0<\lambda<1$，写
$$
 \begin{gathered}
 P=p_*^t=1-D(1-\beta^t),\qquad R=r^t=1-D(1-\lambda^t),\\
 V=v^t=\frac{1-D}{1-b_0}\ge1,\qquad
 \varphi=\frac{[\lambda,\beta]y^t}{G_t(\beta)} .
 \end{gathered}
$$
方括号表示差商，重合处按导数取值；$y^t$ 表示取差商的函数。设 $x$ 在 $[0,t]$ 上连续，改一个固定符号后满足
$$
 x>0,\qquad x/f_v\text{ 不减},\qquad x/f_{p_*}\text{ 不增}. \tag{1}
$$
则有
$$
 \boxed{\quad \lambda|\mathbb E (1-\varphi f_r)x|^2
       <(r-\lambda)\mathbb E\,s(1-\lambda\varphi^2 f_r)x^2 .\quad} \tag{2}
$$
实际需要的只是非零情形；恒零时非严格号显然成立。

## 1. 可移动的纯锚点

置 $\lambda'=\varphi^{1/K}$。首先证明
$$
 \lambda\le\lambda'<1,\qquad
 \frac{\lambda^{-t}-1}{(\lambda')^{-t}-1}\ge \frac1{1-b_0},\qquad
 1-\varphi f_r(s)>0 . \tag{3}
$$
取 $h\in[0,1]$ 按正比于 $[\beta+(1-\beta)h]^K$ 的概率密度，令
$\ell=h/[\beta+(1-\beta)h]$。写 $\mathbb E_h$ 表示此平均。由一次差商的积分
$$
 \varphi=\mathbb E_h[1-(1-\lambda)\ell]^K,\qquad
 K\mathbb E_h\ell=\frac{t-G_t(\beta)}{(1-\beta)G_t(\beta)}
                   =K-\Omega(\beta).
$$
后式也可在 $\lambda=1$ 对前式求导。故 $\lambda'\ge1-(1-\lambda)(1-b_0)$，再用 $z^{-t}-1$ 的凸性便得前两条。因 $\ell\ge h$，且 $h$ 的密度递增，由反向 Chebyshev，
$$
 \varphi\le \int_0^1[1-(1-\lambda)h]^K dh
       \le(1+\lambda^K)/2\le 1-\eta(1-\lambda^t)/2 .
$$
这里第二步用凸函数弦界，第三步用 $z^\eta$ 在 $1$ 的切线。因 $D\le1/5<\eta/2$，故 $\varphi<\min(1,R)$，从而 (3) 成立。

令 $r'=r\lambda'/\lambda$，则
$$
 (r')^t=(\lambda')^t+(1-(\lambda')^t)(1-D)
                    \frac{\lambda^{-t}-1}{(\lambda')^{-t}-1}
       \ge(\lambda')^t+(1-(\lambda')^t)V .
$$
故由 (1) 与 L13kb §1，(2) 在 $(\lambda',r')$ 处严格成立，注意
$\varphi=(\lambda')^K$。此处仅以虚拟参数比较同一 $x$，不改变实际 $\lambda$ 或任何列权。

为拉回原点，对实 $k$ 写
$$
 \mathcal F(\lambda,r;k)=(r/\lambda-1)k^2+
 \mathbb E\{s(1-\lambda\varphi^2 f_r)x^2-2k(1-\varphi f_r)x\}.
$$
其对 $k$ 的极小值正等价于 (2)，原点取极小的
$$
 k_0=\frac{\lambda}{r-\lambda}\mathbb E(1-\varphi f_r)x .
$$
两点的二次系数相同，且
$$
 \begin{aligned}
 \mathcal F(\lambda,r;k_0)-\mathcal F(\lambda',r';k_0)
 &= \varphi\,\mathbb E (f_r-f_{r'})x(2k_0-\varphi c(s)sx),\\
 c(s)&=\frac{\lambda f_r-\lambda' f_{r'}}{f_r-f_{r'}}
 =\lambda-(\lambda'-\lambda)\frac{t+(r^t-1)s}{((r')^t-r^t)s}\\
 &\le\lambda\left(1-\frac1{G_t(\lambda'/\lambda)}\right)
     \le\lambda\eta(1+h_\lambda),\qquad
     h_\lambda=\min\left(\frac1K,\frac{1-\lambda}{2\lambda}\right).
 \end{aligned} \tag{4}
$$
第一条上界用 $t+(r^t-1)s\ge r^t s$。第二条用 $1/G_t$ 的凸性（见 [L08p](L08p-moving-tangent.md) §3，或直接微分）在 $1$ 处的切线
$1/G_t(z)\ge1/t-\eta(z-1)/2$ 及 $1-1/G_t(z)\le1$。
仅 $s>0$ 需计算上式，且此处 $\lambda'>\lambda$ 因 $\beta>0$。

由 (1) 得 $s x(s)\le t x(t)$ 和 $x(s)\ge P x(t) f_{p_*}(s)$。由 (3)，为了使 (4) 非负，只须下述与 $x$ 无关的**纯斜率界**
$$
 J:=\frac{2P\,\mathbb E(1-\varphi f_r)f_{p_*}}{t\varphi(r-\lambda)}
                     \ge \eta(1+h_\lambda) . \tag{5}
$$
于是 $\mathcal F(\lambda,r;k_0)\ge\mathcal F(\lambda',r';k_0)>0$。以下完成 (5)。

## 2. 纯斜率化为一条差商

先设 $D\ne0,\ \lambda\ne\beta$。令 $\mu$ 在 $\beta,\lambda$ 之间，
$$
 y=z^t=1-D+D\mu^t,\qquad F(y)=\frac{1-\mu}{z-\mu}.
$$
注意 $z>\mu$。有精确关系
$$
 J=\frac{2P}{F(P)}\frac{F(R)-F(P)}{R-P},\qquad
 \frac{y F'(y)}{F(y)}=\frac{\zeta}{t G_t(\xi)}[\xi,\zeta]G_t ,
 \qquad \xi=1/z,\quad \zeta=1/\mu . \tag{6}
$$
第一式由 L08r (1) 的
$\mathbb E f_{p_*}=t(1-p_*)/(1-P)$、
$\mathbb E f_r f_{p_*}=t(r-p_*)/(R-P)$ 和
$R-P=D(\lambda^t-\beta^t)$ 代入。第二式直接微分，并用
$(1-z)/(1-\mu)=D G_t(\mu)/G_t(z)$、
$G_t(1/z)=z^{-K}G_t(z)$。在 $D=0$ 或 $\lambda=\beta$ 时最后对原式 (5) 取极限即可。

所需两种导数下界为
$$
 \frac{y F'}F\ \ge\ \frac\eta2
 \begin{cases}
  1+\dfrac{t+1}{3}\dfrac{1-\mu}{\mu},&D<0,\\[4pt]
  1+\dfrac{(t+1)(1-D)}{3}\dfrac{1-\mu}{\mu},&D>0 .
 \end{cases} \tag{7}
$$
为证此式，$G_t(e^w)$ 与 $G_t'(e^w)$ 关于 $w$ 对数凸，这由
$G_t(q)=t\int_0^1(1-s+sq)^K ds$ 及求导后的积分经 Hölder 得到。
因而 $\Omega$ 及 $qG_t''(q)/G_t'(q)$ 递增，在 $1$ 处分别是
$K/2$ 和 $2(K-1)/3$。

若 $D>0$，则 $1\le\xi<\zeta$。由 $G_t'''\ge0$，
$$
 [\xi,\zeta]G_t\ge G_t'(\xi)+(\zeta-\xi)G_t''(\xi)/2
      \ge G_t'(\xi)\left[1+\frac{K-1}{3}(\zeta/\xi-1)\right].
$$
结合 $\Omega(\xi)\ge K/2$，再用
$\zeta/\xi=z/\mu\ge1+(1-D)(1-\mu)/\mu$，即为 (7)。

若 $D<0$，有 $\xi\le1\le\zeta$。令 $H(q)=[q,1]G_t$。有
$$
 H(\xi)=(K-\Omega(\xi))G_t(\xi)\ge (K/2)G_t(\xi),\qquad
 [\xi,1,1]G_t\ge\frac{K-1}{3}H(\xi).
$$
核对后一条：写 $h=1-\xi,\ c=(t-2)/3$；它等价于
$$
 (1+ch)[(1-h)^t-1+th]\le t(t-1)h^2/2.
$$
设 $Q=1+(c-t)h+(t(t-1)/2-ct)h^2$，其首项系数正、判别式负。
比较 $Q/(1+ch)$ 与 $(1-h)^t$ 的对数导数，清分母后为
$$
 (1-h)[(1+ch)Q'-c Q]+t(1+ch)Q
       =h^3 t(t-2)(t-1)(t+1)/18\ge0 .
$$
在 $h=0$ 两者同为 $1$，即证。因 $[\xi,1,\zeta]G_t\ge[\xi,1,1]G_t$（$G_t'''\ge0$），把
$[\xi,\zeta]G_t=H(\xi)+(\zeta-1)[\xi,1,\zeta]G_t$ 代入 (6)，并用
$\zeta[1+(K-1)(\zeta-1)/3]\ge1+(t+1)(\zeta-1)/3$，得 (7)。

## 3. 从对数导数到有限差商

若 $R<P$，在 $[R,P]$ 上有 $yF'/F\ge c_\lambda:=\eta(1+h_\lambda)/2$。确实 $D<0$ 时 $\mu\le\lambda$，由 (7) 直接得出；$D>0$ 时 $\mu\le\beta\le t/(t+1)$，故 (7) 中括号至少 $1+4/15>1+1/K$。积分得
$F(R)/F(P)\le (R/P)^{c_\lambda}\le1+c_\lambda(R/P-1)$，
这给 (5)，注意 $R-P<0$。

若 $R>P,\ D<0$，则 $\mu\le\beta$，故 (7) 给
$yF'/F\ge 2\eta/3\ge16/27$。同时
$$
 1<R/P\le(1-\beta^t)^{-1}\le5/3 ,
$$
用了 $(t/(t+1))^t\le(9/10)^9<2/5$。
因为 $(5/3)^{16/27}>4/3$，幂函数的弦界给
$F(R)/F(P)\ge(R/P)^{16/27}\ge1+(R/P-1)/2$，故 $J\ge1$。

余下 $R>P,\ D>0$。设 $w=\mu^t,\ w_0=\beta^t,\ w_1=\lambda^t$，则 $y=P+D(w-w_0)$。
由 (7) 先有 $F(y)/F(P)\ge (y/P)^{\eta/2}$，再用
$$
 \frac{1-\mu}{\mu}\ge \frac{1-\lambda}{\lambda}+
                   \frac{w_1-w}{t}
$$
和 $(t+1)(1-D)/3\ge8/3$，得
$$
 \frac{P F'(y)}{F(P)}\ge c_\lambda
    [1+\delta(w_1-w)]
       [1+D(w-w_0)/P]^{-(1-\eta/2)},\qquad
 \delta=\frac{(t+1)(1-D)}{3t(1+h_\lambda)}\ge\frac{32}{135}.
$$
两方括号的相应幂均递减，在 $[w_0,w_1]$ 的均匀概率下乘积的均值至少为各均值之积。记 $l=(w_1-w_0)/2$，后者由 Jensen 至少
$$
       (1+\delta l)(1+D l/P)^{-(1-\eta/2)}\ge1 ,
$$
因为 $(1-\eta/2)D/P\le 5/36<32/135$。积分得
$P [P,R]F/F(P)\ge c_\lambda$，即 (5)。所有情形完成。
