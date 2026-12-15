# L13l-b：退化行比下的中心曲率、斜率集中及一次抵消

**位置。** 在 [L13l](L13l-identric-window.md)、[L13la](L13la-jacobi-stability.md)
外，现处理 $K\to\infty,\ L=t(1-a)\to\infty,\ y=t\log X\to\infty$。
本稿证明：若 $b/T$ 比任意 $L$ 的负幂更小，则
$$
                  \sum_j\pi_j\Phi_j<\Theta                         \tag{1}
$$
沿这类序列最终成立。这里 $\epsilon=0$，取 $1/K\le a<1$、$0<\sigma<1$，
不固定行长比下限，不限制列数、斜率或 $\sigma$ 趋端点的速率。
另一分支 $T/b$ 至多为 $L$ 的多项式、统一回代和小扰动另论。
本文不把一条序列分支当作完整下界。经典推导，未 Lean。

## 1. 记号及两个分支共用的尺度界

所有预算均按 [L13k 勘误](L13k-erratum.md) (2′)、(3′)
和 [L08ra 勘误](L08ra-erratum.md)，**不使用** $H_0>C+Km$。
为便于核对，重列记号：
$$
 \begin{gathered}
 t=K+1,\quad d=1-a,\quad L=td,\quad b=a^K,\quad l=1-\sigma d,
 \qquad u=e^{-y/t}=1/X,\quad T=u^t,\quad U=u^{-K},\\
 g=(1-lb)/d,\quad m=\sigma b/g,\quad E=m(1-\sigma),\quad
 \omega=a/d-Kb/(1-b),\quad C=1+(1-m)\omega+Km,\\
 \zeta=a+1/g,\qquad \beta=a/\zeta,\qquad H_0=G_t(\beta),\qquad
 G_t(v)=\frac{1-v^t}{1-v},\\
 A=\{(C-E)(1-T)+tm(1-\sigma+\sigma u)\}/t,\qquad
 \Theta=\frac{XG_K(aX)}g,\quad \Phi_j=X F_j(X).
 \end{gathered}
$$
令 $\sum\pi_j=1,\ \pi_j>0,\ 0<\lambda_j\le1,\ \sum\pi_j/\lambda_j\le1/\beta$。
容许端点 $\lambda_j=1$，均取连续值。写
$$
 H=\sum_j\pi_jG_t(\lambda_j),\quad b_j=G_t(\lambda_j)/H,\quad
 \gamma=H/H_0-1\ge0,\qquad s_0=H_0/H .
$$
称一个量为小余项，记作 $\mathfrak n$，若对每个固定 $N>0$ 它都是
$o(L^{-N})$；$O_*(1)$ 表示至多为 $L$ 的某个固定多项式。
不同位置可表示不同的量。这些符号**不把 $K$ 当成 $O_*(1)$**，
因为 $d$ 可以极小。始终有
$$
 b\le e^{-K L/t}=\mathfrak n,\quad
 a^{-1}=O(L),\quad d g=1+O(b),\quad dH_0=1+O(b),\quad
 1-\beta\sim d,\quad \beta^t\sim ab,\quad m\lesssim db,\quad
 A\sim 1/L,\quad b_j\lesssim L .                             \tag{2}
$$
第二条用 $a\ge1/K$ 且仅在 $a\le1/2$ 时需要；
$\zeta=(1-alb)/(1-lb)=1+O(db)$ 给出 $\beta^t$ 估计。
最后几条用 $d(C-E)=1-d(K+\sigma)l b/(1-lb)$。

令
$$
 \begin{gathered}
 W_0=1-tA/H_0,\quad W=1-tA/H=(W_0+\gamma)/(1+\gamma),\\
 P(s)=1-(1-\beta^t)tAs/H_0,\quad p(s)=P(s)^{1/t},\qquad
 q(s)=\frac{1-\beta}{p(s)-\beta},\qquad P_0=P(1).
 \end{gathered}
$$
这里 $W$ 是 L13k (4) 中的 $W/X^t$。证明
$$
           T+ab\ \lesssim W_0\asymp P_0\lesssim T+Lb.        \tag{3}
$$
先由勘误 (2′) 后的分解，
$$
 H_0 W_0\ge H_0-C-KE-Ka\sigma m
   =abg[t\ell^2R'(a^t)+r^2-\zeta^{-K}],\qquad
       r=\sigma/g,\quad\ell=1-r .
$$
注意 $\ell$ 与 $l$ 不同。若 $a\le1/2$，方括号依 L13k §2 的小 $a$ 下界至少
$a(K-2-Ka)\gtrsim1$；若 $a\ge1/2$，由
$tR'=(K/a-t+b)/(1-b)^2$、$\ell\gtrsim1$ 得方括号趋于无穷。
故 $W_0\gtrsim ab$，而 $P_0=W_0+(1-W_0)\beta^t\asymp W_0$。
用上面 $C-E$ 恒等式及 $P_0=1-tAd/(1-alb)$，直接得
$$
 P_0-T=\frac{b}{(1-alb)(1-lb)}
     \left\{L[\rho-lT]-l^2(1-ab)(1-T)\right\},
       \qquad \rho=l^2+\sigma^2 d(a-u).                    \tag{4}
$$
这是整个证明中需要保留 $a$ 与 $\sigma$ 系数的地方。
右侧为 $O(Lb)$。下界中含 $l^2$ 的两项相加非负，
$LbT=o(T)$。若 $u>a$，尚有
$$
          \frac{bL\sigma^2d(u-a)}T
     \le t(1-a/u)(a/u)^K\le(K/t)^K\longrightarrow e^{-1};
$$
若 $u\le a$ 则该损失不存在。所以 $P_0\gtrsim T$，得 (3)。

## 2. 纯向量的切线损失与列方差

取 [L08r](L08r-jacobi-remainder.md) 的 $\nu,S,e,V_\lambda,f_u$，
$h=Ae-mf_u,\ \mathcal Q(s,V)=s^2V(I-AsV)^{-1}$。定义
$$
 R_j=W+(1-W)\lambda_j^t,\quad r_j'=R_j^{1/t},\quad
 q_j=\frac{1-\lambda_j}{r_j'-\lambda_j},\qquad
 Y_j=\langle f_{r_j'},f_u\rangle=\frac{t}{[r_j',u]z^t}.
$$
这里 $r_j'$ 是正根，不是分摊参数；所有重合差商取连续值。
由 L08r §2，
$$
 \begin{aligned}
 \Phi_j&=1+b_j(A-2m\langle e,f_u\rangle)
                   +\langle h,\mathcal Q(b_j,V_{\lambda_j})h\rangle\\
       &=q_j-2m b_j q_jY_j+
          m^2 b_j^2\big(q_jY_j^2+(1-\lambda_j)
                                 \langle f_u,S f_{r_j'} f_u\rangle\big).
 \end{aligned}\tag{5}
$$
第二行末项的 $f_{r_j'}$ 作乘法算子。由 $q_j=1+Ab_j+
 A^2\langle e,\mathcal Q(b_j,V_{\lambda_j})e\rangle$，
只对纯向量应用 [L08rc](L08rc-jacobi-secant.md) 与 L08r (5) 并保留切线，得
$$
 \sum_j\pi_j q_j\le q(s_0)+(1-s_0)q'(s_0)
     =q(1)-\int_{s_0}^1(1-s)q''(s)\,ds.                    \tag{6}
$$
确实列权为 $s$、角为 $\beta$ 时纯式为
$1+As+A^2\langle e,\mathcal Q(s,V_\beta)e\rangle=q(s)$。
均值用 $\sum\pi_j b_j=1$ 和谐条件，端点列由连续性；$q''\ge0$。

还将反复使用
$$
 \sum_j\pi_j(1+b_j)\min\{1,|\xi_j|^2\}\lesssim\gamma,\qquad
                    \xi_j=(\lambda_j-\beta)/d.             \tag{7}
$$
实则下列非负量均值不超过 $\gamma$：
$$
 \mathcal B(\lambda)=G_t(\lambda)/H_0-1+
         \frac{\beta^2G_t'(\beta)}{H_0}(1/\lambda-1/\beta).
$$
它至少是 $(G_t(\lambda)-H_0-G_t'(\beta)(\lambda-\beta))/H_0$。
在 $|\lambda-\beta|\le d/4$ 的有效区间内，$(1-\lambda)\asymp d$，
$G_t'(\lambda)\asymp d^{-2},\ G_t''(\lambda)\asymp d^{-3}$：
将 $G_t=(1-\lambda^t)/(1-\lambda)$ 求导，因
$t(1-\lambda)\asymp L\to\infty$，含 $\lambda^{t-i}$ 的项相对为
$O((1+L)^2 e^{-cL})$，$i=0,1,2$。
这给局部二次下界。其外由凸性至少有固定正下界；
若 $G_t(\lambda)/H_0$ 很大，则 $\lambda>\beta$，
被减去的切线除以 $H_0$ 仍是 $O(1)$，故还控制 $b_j$。
由此得 (7)。

## 3. $b/T=\mathfrak n$ 时的精确符号

以下附加 $b/T=\mathfrak n$。令
$$
              v=bU,\qquad x=(u-a)/d.
$$
$u>a$，$0<x<1$，$v=\mathfrak n$；
且 $x^{-1}=O_*(1)$，因 $(u/a)^K=1/v$，最终
$u-a\ge a/K$。有 $P_0/T=1+\mathfrak n,\ W_0/T=1+\mathfrak n$，
$u^{-1}=O_*(1)$。展开 $\zeta p(1)-u$ 时必须保留与 $T$ 同阶的项：
$$
 \begin{aligned}
 \frac{\zeta p(1)-u}{dv}
 &=\frac{lT}{1-lb}+
       \frac{\zeta(P_0-T)}{Lb}
         +\mathfrak n\\
 &=\rho-\frac{l^2}{L}(1-T)+\mathfrak n .
 \end{aligned}                                               \tag{8}
$$
第一行用 $(1+h)^{1/t}=1+h/t+O(h^2/t)$，
$h=(P_0-T)/T=O(Lb/T)$，余项除以 $dv$ 后仍为 $O(Lb/T)$。
第二行代 (4)，$lT$ 抵消。因 $q(1)^{-1}=g(\zeta p(1)-a)$，
$\Theta=(1-v)/(g(u-a))$，有
$$
 \boxed{\qquad
 \frac{\Theta}{q(1)}=1+v
 \left[\frac{l^2}{x}\left(1-x-\frac{1-T}{L}\right)
              -2\sigma d+\mathfrak n\right].
 \qquad}                                                     \tag{9}
$$
这里用 $\rho=l^2-\sigma^2 d^2 x$ 和 $l=1-\sigma d$。
同时 $q(1)=(1+\mathfrak n)/x=O_*(1)$，$q(1)\ge1$。

(5) 的正二次项平均为 $v\mathfrak n$。具体地，
$Y_j\le\sqrt{U R_j^{-K/t}}\lesssim U/\sqrt u$，因 $R_j\ge W_0\gtrsim T$；
$\langle f_u,S f_{r_j'} f_u\rangle\le t U/W_0$，
$b_j(1-\lambda_j)\le1/H$。用 $b_j\lesssim L,\ mU\lesssim d v$ 及
$\sum\pi_jq_j\le q(1)$，两类总量均至多 $O_*(v^2)$。
若 (1) 不成立，先丢去负一次项，由 (6)、(9) 被迫有
$$
               \int_{s_0}^1(1-s)q''(s)\,ds\le O_*(v).
$$
而 $P(s)\asymp T$ 在 $1-T\le s\le1$，$p(s)\gtrsim u$。
由 $q(s)=(1-\beta)/(p(s)-\beta)$ 及
$-p''(s)=(K/t^2)(1-P_0)^2 p(s)/P(s)^2$，
有 $q''(s)\gtrsim u/(LT^2)$，这里 $p(s)-\beta\le1-\beta\asymp d$。
于是 $\min\{1,(1-s_0)/T\}^2\le O_*(v)$，即
$$
                        \gamma/T=\mathfrak n .               \tag{10}
$$

此时用 (7)，除掉 $b_j\pi_j$ 质量为 $\mathfrak n$ 的列外，
$|\xi_j|\le\gamma^{1/4}=\mathfrak n$（$\gamma=0$ 时全部等于 $\beta$）。
保留列 $\lambda_j^t=\beta^t(1+\mathfrak n)$，因
$t d/\beta=O_*(1)$。故 $R_j/T=1+\mathfrak n$，进而
$$
        Y_j/U=1+\mathfrak n,\qquad q_j/q(1)=1+\mathfrak n .
$$
前者用 $[r_j',u]z^t$ 的积分式；后者用
$r_j'=u(1+\mathfrak n/t),\ p(1)=u(1+\mathfrak n/t)$，
以及 $p(1)-\beta\asymp d x$。
保留其负一次项，余列该项仍非正，所以 (5)–(6) 给
$$
          \frac{\sum\pi_j\Phi_j}{q(1)}
                   \le 1-2\sigma d v +v\mathfrak n .
$$
和 (9) 比较，负一次项精确抵消，剩下的正量除 $v$ 后至少为
$l^2[L(1-x)-1]/(Lx)$。但 $l\ge a\gtrsim1/L$、
$L(1-x)=t(1-u)\to\infty$（用 $y\to\infty$），故超过小余项。
矛盾，证得 (1)。
