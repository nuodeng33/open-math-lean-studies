# L13a：负质量跨组时的调和分摊与整数证书

这是 [L13b](L13b-balanced-signed-window.md) 的纯标量估计。不同于 [L08f](L08f-continuous-allocation.md)，这里正组的总质量可严格大于一，而另一组的净质量严格为负。为保证下面的分配在矩阵层可实现，使用固定核
$$
             \chi(w)=\frac{4w^{3/2}}{1+w+w^2+w^3}
                    =\frac{2\sqrt w}{1+w}\frac{2w}{1+w^2}\quad(w\ge0).
$$
其为两份单位对角 Gram 核的乘积，故可用于任意大小的跨谱 Schur 收缩。标量证书 [check_l13a.py](check_l13a.py) 只用整数，不是指数采样。经典推导，未 Lean，不主张首创。

## 1. 输入及结论

令 $K\le3$ 足够接近 $3$，$t=K+1$，$a>0$ 足够接近 $1$。置
$$
 G_K(w)=\frac{w^K-1}{w-1},\qquad H_a(w)=\frac{G_K(aw)}{G_K(a)},\qquad
 \omega=H_a'(1)
$$
（差商连续延拓）。给定 $B>0$ 足够接近 $1/3$，$0\le n\le B$，写 $p_0=1+n$。取有限正权 $\pi_j$ 和正数 $u_j$，满足
$$
       \sum\pi_j=1,\qquad \sum_j\pi_j/u_j\le\frac{1+\epsilon}{3p_0^2}.
       \tag{1}
$$
所有充分小要求均可同时固定，$\epsilon\ge0$ 充分小。可选 $0\le\lambda_j\le6/5$，使 $\sum\pi_j\lambda_j=1$。对每列略下标，定义
$$
 \begin{aligned}
 c&=p_0-n\lambda,\quad v=\lambda n^2/B,\quad r=\lambda(\omega+K n),\\
 \theta&=(u-r)/(c+u+v),\quad
 \Phi(x,y)=(\theta x^t+(1-\theta)y^t)^{1/t},\\
 g(w)&=p_0-n\lambda\chi(w) w^{K/2},\qquad
 h(w)=p_0+\lambda(H_a(w)-p_0),\\
 d(x,y)&=(c+u+v)\Phi(x,y)-u x-v\chi(x/y)^2 y,\qquad
 J=(c+u+v)\Phi(x,y)-(u-r)x-(c+v+r)y .
 \end{aligned}
$$
则 $c\gtrsim1,\ u-r\gtrsim u,\ c+v+r\asymp1,\ |g|\lesssim1,\ h(w)\asymp1+\lambda w^{K-1}$，且有常数 $c_*>0$ 使
$$
 \begin{aligned}
 &d_j(x,y)\gtrsim y+\min(1,u_j^{1/t})x,\qquad 0\le J_j\lesssim d_j(x,y),\\
 &\sum_j\pi_j\frac{g_j(x/y)^2 y^K}{d_j(x,y)}
 \le y^{K-1}H_a(x/y)-c_*(x-y)^2(x+y)^{K-3},\\
 &J_j\frac{g_j(x/y)^2 y^K}{d_j(x,y)^2}
          +y^{K-1}\left(1-\frac{g_j(x/y)y}{d_j(x,y)}\right)^2
                         \lesssim (x-y)^2(x+y)^{K-3}.
 \end{aligned}\tag{2}
$$
$x,y\ge0$，在 $y=0$ 由连续极限取值，双零时所有加权量置零。正质量有统一下界的一批列满足 $u_j\gtrsim1$。这里不要求 $g(w)$ 保持正号。

## 2. 单点不等式及精确整数证书

先证明对 $0\le\lambda<6/5$ 和
$$
             D=6-5\lambda,\qquad u=U/D,\qquad
             U=(1-\eta)\,3p_0^2
$$
只要 $\eta\ge0$ 足够小，就有统一的
$$
              d(w,1)-g(w)^2/h(w)\gtrsim (w-1)^2/(1+w)
                         \qquad(0\le w<\infty).\tag{3}
$$
在中心 $K=3,\ a=1,\ B=1/3,\ \eta=0$，有 $\omega=1$，$r=\lambda(1+3n)$，$v=3\lambda n^2$，且 $U-rD\ge3(1+n)^2-\frac95(1+3n)>0$。$c\ge14/15$，$h(0)\ge2/15$，$h$ 递增；这些严格下界在小扰动下保持为正。又 $0\le\chi\le1$，$K\le3$ 使 $\chi(w)w^{K/2}$ 一致有界。

设
$$
 \begin{aligned}
 b&=U+D(c+v),\quad e=(U-Dr)w^t+D(c+v+r),\\
 f&=U w+D(v\chi(w)^2+g(w)^2/h(w)).
 \end{aligned}
$$
则 (3) 的左侧在 $D>0$ 时为 $[(b^{t-1}e)^{1/t}-f]/D$。在中心置
$$
 G=1+w+w^2,\quad W=G+w^3,\quad H=3p_0+\lambda(G-3p_0),\quad
 L=H W^2,\quad R=p_0 W-4\lambda n w^3 .
$$
这时 $fL=U w L+D(16 v w^3 H+3R^2)$，故以下是整数多项式：
$$
        Q=\frac{b^3 e L^4-[U w L+D(16 v w^3 H+3R^2)]^4}{D(w-1)^2}.
        \tag{4}
$$
对 $w\ge0,\ n\in[0,1/3],\ \lambda\in[0,6/5]$，它严格正；而 $w^{34}$ 系数在 $\lambda>0$ 时严格正。证明见如下可复核的整数证书。

运行
```
python3 -I MI01/check_l13a.py
```
程序展开分子，先按 $1-w,1-w,6-5\lambda$ 作无余整数除法，再乘回验证完全相等。$Q$ 在 $(w,n,\lambda)$ 的逐变量次数是 $(34,12,11)$。保持 $w$ 不动，把 $n,\lambda$ 分别用
$$
        n=\frac{z}{3(1+z)},\qquad
        \lambda=\frac{l_0+l_1 y}{5(1+y)},\qquad
        (l_0,l_1)=(0,3)\ \text{或}\ (3,6)
$$
替换，乘 $[3(1+z)]^{12}[5(1+y)]^{11}$。低区间 $5460$ 个系数中 $5200$ 正、$260$ 零，高区间 $5460$ 个系数全部正。程序还验证两区间 $w^0$ 项在 $(z^0,z^{12})\times(y^0,y^{11})$ 的四个角上严格正，故包括全部端点也严格正。$w^{34}$ 项作同一检查，允许第一组 $y^0$ 角为零，故在 $\lambda>0$ 仍严格正。只需二项展开和整数四则运算；没有对 $w,n,\lambda$ 离散采样。

## 3. 连续参数与无穷端

在任意固定有界 $w$ 区间，函数
$$
                    \frac{b^{t-1}e-f^t}{D(w-1)^2}\tag{5}
$$
连续延拓到 $D=0$、$w=1$，且在中心参数下严格正。为处理 $D=0$，先暂将 $D$ 当作独立变量，其余 $c,v,r,g,h$ 固定；分子在 $D=0$ 恒等为零，除 $D$ 可用一阶积分差商，含 $w=0$ 时 $f=0$ 也连续。为处理 $w=1$，注意对所有参数恒有
$$
 g(1)=h(1)=c,\quad g'(1)=-K n\lambda/2,\quad h'(1)=\lambda\omega .
$$
因此 $(g^2/h)'(1)=-r$。另一方面 $d(1,1)=c,\ \partial_w d(w,1)|_{w=1}=-r$，因为 $\chi'(1)=0$。故除 $D$ 后仍有双零，在此邻域所有幂的基数为正，可连续除 $(w-1)^2$。中心的 (5) 恰为 $Q/L^4$，严格性由 §2 给出。因此在紧集上连续扰动保持严格下界；$n\in[0,B]$ 可用 $n/B\in[0,1]$ 参数化。通过 $t$ 次幂的差商有界即得 (3) 在有界区间的统一估计，包括任意小的 $D>0$。

无穷端只须证明 $d(1,0)$ 一致严格正。按定义
$$
       d(1,0)=\frac{[b^{t-1}(U-Dr)]^{1/t}-U}{D} .
$$
它在 $D=0$ 连续延拓，值为 $[(t-1)(c+v)-r]/t$。在中心且 $\lambda>0$ 时，(4) 的 $w^{34}$ 系数是
$$
        \lambda^4\, [b^3(U-Dr)-U^4]/D
$$
（在 $D=0$ 也按连续极限）。故 $d(1,0)>0$。$\lambda=0$ 时由 $r=v=0$ 和 $c>0$ 直接成立。固定紧参数域后可统一扰动保持此下界。又 $d(w,1)\ge w d(1,0)-v$，$g^2/h$ 一致有界，故在充分大 $w$ 上有 (3)，其余由上段处理。没有使用 $\chi(w)w^{K/2}$ 在 $(K,w)=(3,\infty)$ 的联合连续性。

## 4. 谐预算与相对余量

固定上面的 $\eta>0$ 充分小，此后再取 $\epsilon\le\eta/2$。令
$$
 \lambda'_j=\max\left(0,\frac{6-U/u_j}{5}\right),\qquad
 M=\sum_j\pi_j\lambda'_j,\qquad \lambda_j=\lambda'_j/M .
$$
由 (1) 有 $M\ge1+\eta/10$，故 $\lambda_j<6/5$。若 $\lambda_j>0$，则 $u_j\ge U/(6-5\lambda_j)$。固定 $\lambda_j$ 时，$d$ 随 $u$ 不减，因为关于 $u$ 的导数为
$$
             (1-1/t)\Phi+x^t/(t\Phi^{t-1})-x\ge0 .
$$
故 (3) 对这些列仍成立，且 $u_j-r_j\gtrsim u_j$ 由 $U-D r$ 的统一正下界可知。特别 $d(w,1)\gtrsim 1+w$：近 $w=1$ 用 $g(1)=h(1)=c\gtrsim1$，其它处用 (3)。由 $g^2/h$ 有界，
$$
 h-\frac{g^2}{d(w,1)}
 \ \gtrsim\ h(w)\frac{(w-1)^2}{(w+1)^2}
       \qquad(\lambda>0),
$$
因为 $1-(g^2/h)/d$ 随 $d$ 不减，可先取 (3) 提供的下界。$\lambda_j=0$ 时，$r=v=0,\ g=h=p_0$，由幂平均 $d(w,1)\ge p_0$，且 $d(1,0)=[u(c+u)^K]^{1/t}-u\gtrsim\min(u^{1/t},1)$。故 (2) 首行的分母下界总成立。又 $\sum\pi_j\lambda_j=1$，$0\le\lambda_j\le6/5$，所以带正 $\lambda_j$ 的质量至少 $5/6$，又这些列 $u_j\gtrsim1$。按质量相加，用 $\sum\pi_j h_j=H_a$，恢复齐次即得 (2) 第二行。

最后 $J\ge0$ 由幂平均。对正 $\lambda$，由 $J=d+r x-(c+v+r)y+v\chi^2y$ 和 $d\gtrsim x+y$ 有 $J\lesssim d$；零 $\lambda$ 时 $J=d-cy$ 亦成立。在 $x\asymp y>0$ 时 $\partial_x^2\Phi=K\theta(1-\theta)x^{t-2} y^t/\Phi^{2t-1}$，且 $(c+u+v)(1-\theta)=c+v+r\lesssim1$。因此由 $J(y,y)=\partial_xJ(y,y)=0$ 及 $d(y,y)=g(1)y$ 的 Taylor 界得 (2) 末行。其它区域用 $J\lesssim d,\ d\gtrsim y$ 和 $g$ 有界即可。证毕。
