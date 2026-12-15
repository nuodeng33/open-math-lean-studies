# L13l-a：退化行比中的纯 Jacobi 余差与双极点稳定性

**结论。** 用 [L13l](L13l-identric-window.md) 的参数，改记
$$
       L=t(1-a),\quad K=t-1,\quad b=a^K,\quad X=e^{y/t},\quad u=X^{-1}.
$$
固定任意 $Y_0<\infty$。当 $K\to\infty,\ L\to\infty$ 时，
在 $0\le y\le Y_0$、$0\le\sigma\le1$ 上，[L08r](L08r-jacobi-remainder.md) (6)
对真实向量 (7) 成立。此处 $\beta=Z/(1+Z)$、$\epsilon=0$，
$H\ge H_\beta=G_t(\beta)$ 任意；统一性允许任意斜率分布。
因此对每个充分大的固定 $K$、$L$ 充分大而 $(a,\sigma)$ 位于
$(0,1]\times(0,1)$ 的给定紧集时，由 L08r (5) 求均值与
[L08ra](L08ra-shifted-center.md) 得到 [L13k](L13k-scalar-budget.md) (6)
在此段的严格余量。本文只处理有界 $y$，不是全部谱比结论。经典推导，未 Lean。

## 1. 定量版纯向量不等式

先只用 $K\ge8,\ 0<\beta,\lambda<1,\ 0\le D\le1-c_0$，记
$$
 \begin{gathered}
 P=1-D(1-\beta^t),\quad p=P^{1/t},\quad r=[1-D(1-\lambda^t)]^{1/t},\\
 B=1/p,\quad Y=r/p,\quad R=Y-\lambda B,\quad
 \varphi=[\lambda,\beta]z^t/G_t(\beta),\\
 L_\beta=1+K(1-\beta),\qquad h_\lambda=\min\{1,K(1-\lambda)\}.
 \end{gathered}
$$
差商作用于 $z\mapsto z^t$，$p$ 在本稿只指正根。令 $\nu,f_v$
如 L08r (1)。证明
$$
 \mathcal D(1):=
 \int s(f_B-\lambda\varphi^2 f_Y)\,d\nu
    -\frac\lambda R\left|\int(f_B-\varphi f_Y)\,d\nu\right|^2
       \ \gtrsim_{c_0}\ \frac{K h_\lambda}{L_\beta}.       \tag{1}
$$

**从倒数割线提取尺度。** 令 $x=B^t,\ e=(\lambda^t-\beta^t)/(1-\beta^t)$。
对 $0\le v\le1$ 写
$$
 x_v=1+v(x-1),\quad B_v=x_v^{1/t},\quad
 Y_v=[1+e(x_v-1)]^{1/t},\quad R_v=Y_v-\lambda B_v,\quad
 U=\beta B_v,\quad W=\frac{\beta Y_v}{\lambda}.
$$
有 $0<U<1,\ W>U$；设
$$
 \rho=W/U,\quad M=G_t(1/W)/G_t(1/U)
       =\rho^{-K}G_t(W)/G_t(U).
$$
把 [L08rc](L08rc-jacobi-secant.md) (2) 直接代入该稿 (4) 的二阶积分式，
并将该稿 $\mathscr D$ 除 $R$，得
$$
 \begin{aligned}
 \mathcal D(1)
 &=K\int_0^1 (1-v)\frac{B_v}{x_v^2}
   \left[\frac{(1-\lambda)(\beta Y_v-\lambda)}
                   {(\lambda-\beta) R_v}\right]^2
                \mathcal B(\rho,M)\,dv,\\
 \mathcal B(\rho,M)&=1-M^2/\rho-
                     \frac{2(1-M)^2}{K(\rho-1)} .
 \end{aligned}\tag{2}
$$
例如 L08rc 的二阶导中 $1-z=(W-1)/(W-U)$，
$a'=U/(t\beta^t x_v)$；这两项给出上式方括号和 $B_v/x_v^2$。
$\lambda=\beta$ 用连续值，$x=1$ 时同样成立。被积式非负。

只看 $0\le v\le c(c_0)$，使 $e(x_v-1)$ 和 $x_v-1$ 绝对值小于一个小常数。
即便 $\beta$ 很近 $1$，也可如此取：$x-1=D(1-\beta^t)/P$。又
$$
 |Y_v-1|\lesssim v c_0^{-1} |\lambda-\beta|,\qquad
 0\le\log(B_v/Y_v)\lesssim v c_0^{-1}(1-\lambda)
$$
由 $|[\lambda,\beta]z^t|\le t,\ (1-\lambda^t)\le t(1-\lambda)$ 立即得出。
所以缩短这段后，$|\beta Y_v-\lambda|\ge|\lambda-\beta|/2$，
$R_v\le B_v(1-\lambda)$，方括号的绝对值有一致正下界，而且
$\tau:=K\log\rho\ge K(1-\lambda)/2$。只须证
$$
              \mathcal B(\rho,M)
                 \gtrsim \min(1,\tau)/L_\beta .             \tag{3}
$$

**余差估计。** 由 $G_t(q)=t\int_0^1(1-s+sq)^Kds$，
$\log G_t(e^w)$ 凸（被积函数对 $w$ 对数凸，再用 Hölder），
故 $\Omega(q)=qG_t'(q)/G_t(q)$ 递增。又
$\Omega(e^{-1/K})\gtrsim K$，因为 $\Omega(q)=q/(1-q)-tq^t/(1-q^t)$，
除以 $K$ 后有严格正极限 $1-1/(e-1)$，在有限紧区也严格正。
于是
$$
     e^{-\tau}\le M\le\exp[-c\min(1,\tau)] .
$$
下界用 $G_t(W)\ge G_t(U)$，上界在 $\log(1/U)$ 左侧长度
$\min(1,\tau)/K$ 上积分 $\Omega$。

若 $\tau\ge1$，由 $(1-M)^2/(1-M^2/\rho)$ 随 $M$ 递减，有
$$
 \frac{2(1-M)^2}{K(\rho-1)(1-M^2/\rho)}
   \le\frac{2(1-e^{-\tau})^2}{\tau(1-e^{-2\tau})}
   =\frac{2\tanh(\tau/2)}{\tau}\le2\tanh(1/2)<1.
$$
此时 $1-M^2/\rho\gtrsim1$，即得 (3)。

设 $0<\tau\le1$，写 $M_0=e^{-\tau}$。由 L08rc §1 的 Cauchy 不等式，
$\mathcal B(\rho,M_0)\ge(1-\rho^{-2K-1})/(2K+1)\gtrsim\tau/K$，
$\mathcal B(\rho,1)=1-1/\rho\gtrsim\tau/K$。二次多项式
$\mathcal B$ 关于 $M$ 凹，所以当 $\beta\le1/2$ 时已足够。
若 $\beta>1/2$，还可用其高出两端弦的精确余量
$$
        \left(\rho^{-1}+\frac2{K(\rho-1)}\right)
                       (M-M_0)(1-M).
$$
这里 $1-M\gtrsim\tau$，$K(\rho-1)\lesssim\tau$，且
$$
 M-M_0\ge M_0\frac{\tau}{K}\Omega(U)
        \gtrsim \tau/L_\beta .
$$
末步用 $U\ge\beta$ 以及 $\Omega(\beta)\gtrsim K/L_\beta$：
当 $K(1-\beta)\le1$，可用 $\Omega(1-1/K)/K$ 的正极限和紧性；
当 $K(1-\beta)\ge1$，用 $\Omega(\beta)$ 的显式式子，
所减项与首项之比
$t(1-\beta)\beta^K/(1-\beta^t)\le t(1-\beta)/(e^{t(1-\beta)}-1)\cdot e^{1-\beta}$。
也可统一直接用
$$
 \frac{t(1-\beta)\beta^K}{1-\beta^t}
     =\frac{t\beta^K}{G_t(\beta)}
     \le\left(1+\frac{K(1-\beta)}{2\beta}\right)^{-1},
$$
其中 $G_t(\beta)/(t\beta^K)$ 是在 $[1,1/\beta]$ 上的 $K$ 次幂平均，
用 Bernoulli 即得。故 (3) 成立。带回 (2) 即证 (1)。

## 2. 稳定范围是相对余量，不需要任意向量序

令 $\mathcal D(w)$ 为 (1) 第一积分乘入 $|w|^2$、第二积分乘入 $w$
所得的差。只要 $\|w-1\|_\infty\le h\le1$，即有
$$
               |\mathcal D(w)-\mathcal D(1)|
                          \lesssim_{c_0} K h_\lambda h.       \tag{4}
$$
实则 $B^t,Y^t\in[c_0,c_0^{-1}]$，且
$B^t-Y^t=D(1-\lambda^t)/P=O_{c_0}(h_\lambda)$。
$1\ge\varphi\ge\lambda^K$（见 L08rb §2），故
$f_B-\varphi f_Y$ 与 $f_B-\lambda\varphi^2 f_Y$ 都一致为
$O_{c_0}(h_\lambda)$。再用
$$
 R=\frac{(1-D)(1-\lambda^t)}
          {P\,[Y,\lambda B]z^t}\gtrsim_{c_0} h_\lambda/K
$$
和 $s\le t$ 即得 (4)。

由 [L08rb](L08rb-jacobi-pure-anchor.md) §1 的 Möbius 变元，L08r (6)
对 $x=f_p\widetilde w$ 等价于 $\mathcal D(w)\ge0$，其中 $w$ 是
$\widetilde w$ 经该变元复合所得的函数。
结合 (1) 与 (4)，只须某个非零倍数的 $\widetilde w$
与 $1$ 的一致误差是 $o(1/L_\beta)$。这是针对纯向量邻域的定量余量，
不与 L08r §4 的任意向量反例冲突。

## 3. 代入真实双极点

取 $L=t(1-a)\to\infty$、$0\le y\le Y_0$、$T=u^t=e^{-y}$。沿用 L13l §1 的
$g,m,C,E,Z$；此时
$$
 b\le e^{-K L/t},\quad g(1-a)=1+O(b),\quad
 H_\beta(1-a)=1+O(b),\quad
 C(1-a)=1+O(Lb),\quad m\lesssim (1-a)b,\quad L_\beta\asymp L .
$$
这里 $1-\beta=1/(1+ag)$，$\beta=a/(a+1/g)\le a$；
$C$ 式用 $\omega=a/(1-a)-K b/(1-b)$。由
$$
 A=(C-E)(1-T)/t+m(1-\sigma+\sigma u),\qquad D=tA/H,\quad H\ge H_\beta
$$
有 $0\le D\le1-e^{-Y_0}+O(Lb)$，故可用前两节，常数只依赖 $Y_0$。
若 $y=0$，$h_u=Ae-mf_u=0$；若 $y>0$，则
$$
 A-m\gtrsim(1-T)/L,\qquad
 \left\|\frac{h_u}{A-m}-e\right\|_\infty\lesssim_{Y_0} L b .
$$
写 $M_*=A H_\beta/H$。由 L08r (2) 后的秩一求逆，
$$
 (I-M_*V_\beta)^{-1}v
   =f_p\left(v+M_*\frac{1-\beta}{p-\beta}\langle f_p,v\rangle e\right).
$$
这里 $p^t\ge c_0,\ (1-\beta)/(p-\beta)\le1/c_0$，后者可由
$(p^t-\beta^t)/(1-\beta^t)=1-D$ 及
$[p,\beta]z^t\le[1,\beta]z^t$ 得出。
在 $v=e$ 时括号恰为 $(1-\beta)/(p-\beta)$；
对 $v=h_u/(A-m)$，相对扰动为 $O_{Y_0}(L b)=o(1/L_\beta)$。
因此 §2 适用，证得所述结论。
