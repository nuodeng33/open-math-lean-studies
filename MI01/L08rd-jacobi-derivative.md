# L08r-d：纯形状沿列角的单调性，及真实双极点上的精确失效

**范围。** 在 [L08r](L08r-jacobi-remainder.md) (6) 中配方，尝试把整段不等式加强成逐角导数同号。纯形状上可行，并得到一个完全显式的余差；真实双极点上即使 $K=8$、$\lambda$ 取自满足谐预算的两点分布也会失败。该见证**不反驳 L08r (6)**，更不反驳 MI-01。经典推导；反向见证仅用标准库有理区间，可运行 [check_l08rd.py](check_l08rd.py)。未 Lean，未主张首创。

## 1. 导数检验

取实 $t>1,\ K=t-1,\ \theta=1/t,\ \eta=1-\theta,\ 0<\beta,\lambda<1,\ 0<D<1$。
记
$$
 P=p^t=1-D(1-\beta^t),\qquad R=r^t=1-D(1-\lambda^t),\qquad
 \varphi=\frac{[\lambda,\beta]v^t}{G_t(\beta)},\quad
 G_t(v)=(1-v^t)/(1-v).
$$
$p$ 暂指 $p_*$ 而非 Schatten 指数。$f_z(s)=(1+(z^t-1)s/t)^{-1}$，
$\mathbb E$ 指 L08r (1) 的 Jacobi 概率。固定实有界形状 $x(s)$，对任意实常数 $k$ 令
$$
 \mathcal F_\lambda(k)=(r/\lambda-1)k^2
     -2k\,\mathbb E(1-\varphi f_r)x
       +\mathbb E\,s(1-\lambda\varphi^2 f_r)x^2 .
$$
$\mathcal F_1=0$。故若 $-\partial_\lambda\mathcal F_\lambda(k)\ge0$
对全部 $\lambda,k$ 成立，则 L08r (6) 成立。检验单列导数时固定 $\beta,D,x$，不对列权作联动微分。

令
$$
 B=\lambda\partial_\lambda\log\varphi,\quad
 \delta=D\lambda^t/R,\quad
 s/t=\frac{w/t}{R(1-w/t)+w/t},\qquad X(w)=x(s)/f_r(s).
$$
则导数条件等价于
$$
 \mathscr D=(1-\delta)\mathbb E\,[w(1+2B-\delta w)X^2]
                  -(\mathbb E\,[(B-\delta w)X])^2\ge0.          \tag{1}
$$
事实上 $-\lambda\partial_\lambda\mathcal F$ 的 $k^2$ 系数是 $(1-D)/(\lambda r^K)$，
一次系数为 $-2\varphi\,\mathbb E f_r(B-\delta R s f_r)x$，常数项为
$\lambda\varphi^2\mathbb E s f_r(1+2B-\delta R s f_r)x^2$。
按 [L08rb](L08rb-jacobi-pure-anchor.md) §1，
$s f_r=w/R,\ f_r^2d\nu(s)=r^{-K}d\nu(w)$；配平方即得 (1)。

## 2. 纯形状上导数严格

取 $x=f_p$。改用 §1 相同变元但以 $p$ 代 $r$，并置
$$
 b=\beta/\lambda,\quad \rho=D\beta^t/P,\quad
 V=R/P=1-\rho+\rho b^{-t},\quad v=V^\theta,\quad
 y=bv=(\rho+(1-\rho)b^t)^\theta.
$$
有 $0<\rho<1$。以下导数对 $b$，有 $y'>0$。定义
$$
 U=G_t(1/b)\mathbb E f_v,\qquad
 W=b^{-1}G_t(1/b)^2\mathbb E\,s f_v .
$$
$\mathcal F$ 中依赖 $b$ 的项恰为
$$
 (p/\beta)y k^2+\frac{2(\beta/p)^K}{G_t(\beta)}U k
             -\frac{(\beta/p)^{2K+1}}{G_t(\beta)^2}W .
$$
故导数条件等价于 $-y'W'-(U')^2\ge0$。直接使用 L08rb §1 的两个积分，
$$
 U=\frac t\rho\,\frac{y-b}{1-b},\qquad
 W=\frac{t^2}{\rho^2}\,\frac{b-y+\rho\theta\ell}{(1-b)^2},
 \qquad \ell=b^{-K}-b .
$$
取 $s_0=b^t,\ z=y^t=s_0+\rho(1-s_0)$，定义
$\Phi(s)=s^\eta(1-s^\theta)^2/(1-s)$，在 $1$ 连续延拓。若 $b\ne1$，有
$$
 -y'W'-(U')^2
 =\frac{t^2 y'}{\rho^2(1-b)^2}
       \frac{\Phi(s_0)+\Phi'(s_0)(z-s_0)-\Phi(z)}{\Phi(s_0)} . \tag{2}
$$
展开左端即可，使用 $\Phi(z)/\Phi(s_0)=((1-y)/(1-b))^2/y'$、
$(1-s_0)\Phi'(s_0)/\Phi(s_0)=-\theta(\ell'+2\ell/(1-b))$。
又 $\Phi(s)=-[1,s]H$，其中
$$
 H(s)=s^\eta-2s+s^{1+\theta},\qquad
 H'''(s)=\theta(1-\theta^2)s^{-2-\theta}(1-s^{2\theta}).
$$
由差商的积分公式，$\Phi''$ 在 $s<1$ 严负、$s>1$ 严正。
这两侧的 $\Phi$ 分别正、负，所以 (2) 始终严格正。
在 $b=1$ 展开 $\Phi(1+h)=-\theta^2 h+
 \theta^2(1-\theta^2)h^3/12+O(h^4)$，(2) 的连续值为
$t^4(1-\rho)(1-\theta^2)(3-\rho)/12>0$。此为 [L08rc](L08rc-jacobi-secant.md)
正 $D$ 部分的逐角加强；没有把纯形状当成真实形状。

## 3. 真实双极点上导数变号

用 [L13k](L13k-scalar-budget.md) §1 的 $g,C,m,E$ 及
[勘误](L13k-erratum.md) 的正分母。取
$$
 t=9,\quad a=13/100,\quad \sigma=9999/10000,\quad
 u=127/1000,\quad \lambda=17/100 .
$$
令 $\beta=ag/(1+ag),\ H_0=G_t(\beta),\
 H=H_0+10^{-12}(t-H_0)$。在 $\lambda,\beta$ 两点取权
$\pi=(H-H_0)/(G_t(\lambda)-H_0),\ 1-\pi$。则 $0<\pi<1$，
谐预算 $\pi/\lambda+(1-\pi)/\beta<1/\beta$ 满足，$H$ 为实际均值。
设置
$$
 T=u^t,\quad A=((C-E)(1-T)+tm(1-\sigma+\sigma u))/t,\quad D=tA/H,
 \quad \chi=\frac{1-\beta}{p-\beta}
      \left(1-\frac{tmH_0}{H}\frac{p-u}{P-T}\right).
$$
有 $0<T<P<R<1$。按 L08r (7) 对 $x$ 乘非零常数 $P/[m(1-T)]$ 归一，得到
$$
 x=f_p(n-P(s/t)f_u),\qquad n=\frac{P(A\chi-m)}{m(1-T)} .
$$
记 $L=P/R,\ Z=T/P$，则 §1 的 $X$ 为
$$
 X=(n+1/(1-Z)) f_{L^\theta}
             -(1/(1-Z)) f_{(LZ)^\theta}.
$$
精确有理区间计算给出
$$
 \boxed{-2.237<\mathscr D<-2.236},\qquad
 764\cdot10^{-12}<
 p^{2K}\!\left[(r-\lambda)\mathbb E\,s(1-\lambda\varphi^2 f_r)x^2
          -\lambda(\mathbb E\,(1-\varphi f_r)x)^2\right]
    <766\cdot10^{-12}.                                      \tag{3}
$$
因此不可要求逐角导数条件对所有真实形状成立；原整段不等式在此点有严格正余量。

**复核方法。** 置 $H(c,d)=\mathbb E f_{c^\theta}f_{d^\theta}=
t[c,d]v^\theta$，$H(c,c)=c^\theta/c$。设 $J,N$ 在同一积分中分别多乘
$s,s^2$。则 $J(c,d)=t(H(1,d)-H(c,d))/(c-1)$，
$N(c,d)=t(J(d,1)-J(c,d))/(c-1)$。原式用
$x=(n+P/(P-T))f_p-(P/(P-T))f_u$，另以
$\mathbb E\,s f_r f_{c^\theta}f_{d^\theta}=t(H(R,d)-H(c,d))/(c-R)$。
这些式子由相减消一极点得到，所有实际分母非零。
脚本用分母 $2^{240}$ 的有理区间夹住各九次根，随后四则区间运算，
断言 (3)，不使用数值积分或浮点符号判断。
