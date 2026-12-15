# L13l-c：幂尺度分支的 Jacobi 真中心比较

**结论。** 取 [L13lb](L13lb-curvature-concentration.md) §1 的全部参数、约定和修正预算。
在 $K\to\infty,\ L=t(1-a)\to\infty,\ y\to\infty$ 时，若对某固定 $N$
有 $T/b\le L^N$，仍有
$$
                         \sum_j\pi_j\Phi_j<\Theta                         \tag{1}
$$
沿序列最终成立。此处 $1/K\le a<1,\ 0<\sigma<1,\ \epsilon=0$；
允许任意列数，$0<\lambda_j\le1$。这补上 L13lb 的另一分支。
关键是在 $H$ 略大于 $H_0$ 时，**不**把真实向量替成纯向量：
保留真中心对标量权的导数，用它直接吸收远斜率。
下文为经典证明，未 Lean；矩阵回代另列。

## 1. 共同参数和失配大的一支

全程使用 L13lb (2)–(7)；$O_*(1)$ 指至多为 $L$ 的某固定幂，
$\mathfrak n$ 比 $L$ 的任意负幂小，常数可依赖 $N$。
由 L13lb (3)，
$$
       c ab\le W_0\lesssim P_0\asymp W_0,\qquad
       W_0\lesssim b\,O_*(1)=\mathfrak n,\qquad T\lesssim W_0 .
                                                               \tag{2}
$$
标量靶有两种有用下界：
$$
            \Theta\gtrsim L/\log L,\qquad
            \Theta\ge bU/(ag).                               \tag{3}
$$
后式因 $G_K(aX)\ge(aX)^{K-1}$。前式若 $u\le a$，用
$\Theta\ge K/(ag)$。否则写 $z=u/a>1$，则 $z^t=T/(ab)\le O_*(1)$，
$0<\log z\lesssim(\log L)/t$，且
$\Theta=(1-z^{-K})/(ag(z-1))\gtrsim K/[ag(1+K\log z)]$，即得。

令 $\gamma=H/H_0-1$、$s_0=1/(1+\gamma)$。先设 $\gamma\ge b^{1/4}$，
故 $W\ge1-s_0\gtrsim b^{1/4}$。由 L13lb (6)，
$$
 \sum\pi_j q_j\le q(s_0)+(1-s_0)q'(s_0)
       \lesssim q(s_0)+q(s_0)^2/L\lesssim L^{1/4}.          \tag{4}
$$
确实 $P(s_0)\ge1-s_0$，给导数界。且
$p(s_0)\ge2^{-1/t}a^{1/4}$，因 $1-s_0\ge b^{1/4}/2$；
所以 $p(s_0)-\beta\gtrsim d a^{1/4}$，用
$\beta\le a,\ 1-a^{3/4}\ge3d/4,\ 1/t=o(d)$。
因此 $q(s_0)\lesssim a^{-1/4}\lesssim L^{1/4}$。

对任意 $\gamma$ 定义
$$
 b_\lambda=G_t(\lambda)/H,\qquad
 Q(\lambda)=\langle h,\mathcal Q(b_\lambda,V_\lambda) h\rangle,\qquad
 Q_*(s)=\langle h,\mathcal Q(s,V_\beta) h\rangle .
$$
$h=Ae-mf_u$，$e$ 为 Jacobi 空间的单位常函数，$\|f_u\|^2=U$。
[L08r](L08r-jacobi-remainder.md) (2) 给
$\|\mathcal Q(b_\lambda,V_\lambda)\|\le b_\lambda t/(HW)\lesssim b_\lambda L/W$。
拆成两个向量及直接取范数分别得（省角下标的 $q_\lambda$ 指 L13lb §2 的 $q_j$）
$$
 \begin{aligned}
 Q(\lambda)&\le 2(q_\lambda-1)+O(b_\lambda Lm^2U/W),\\
 Q(\lambda)&\lesssim \frac{b_\lambda}{W}(1/L+Lm^2U).
 \end{aligned}                                               \tag{5}
$$
结合 (4)，
$\sum\pi_j\Phi_j\lesssim L^{1/4}+ L d^2 b^{3/4}(bU)=o(\Theta)$，
最后一步用 (3)，因为 $ag\lesssim1/d$。这就解决了本支。

## 2. 真中心导数的下界

以下 $0\le\gamma<b^{1/4}$。故
$$
 W\asymp W_0+\gamma,\qquad W\le e^{-cL},\qquad
             B_0=m^2U/W_0 .
$$
$B_0$ 不假设有上界。证明
$$
 Q_*(1)-Q_*(s_0)\ \gtrsim\
       \frac{\gamma}{W}\left(\frac{La}{(\log L)^2}+L B_0\right).
                                                               \tag{6}
$$
对 $1-W_0\le s\le1$，有 $P=P(s)\asymp W_0,\ p=P^{1/t}\ge\beta$，
且 $P/\beta^t\le O_*(1)$。于是
$p-\beta\le t^{-1}\log(P/\beta^t)\lesssim(\log L)/t$，
$q=q(s)\gtrsim L/\log L$。对 $V_\beta$ 用标量函数演算求导，
$$
 Q_*'(s)\ge s\langle x,V_\beta x\rangle,\quad
 x=(I-AsV_\beta)^{-1}h
   =f_p(c_s-mf_u),\quad
 c_s=Aq(1-msY_s),\quad Y_s=\langle f_p,f_u\rangle .
$$
最后一式是 L08r (7)。$Q_*'$ 在 $[0,1]$ 非负；
$V_\beta\succeq(1-\beta)S$，在 Jacobi 变量 $s'\ge t/2$ 上
$(1-\beta)s'\gtrsim L$。

为避免两项相消，使用下面的双区间估计，对任意实 $c$ 都有
$$
 \int_{s'\ge t/2} f_p(s')^2|c-mf_u(s')|^2\,d\nu(s')
       \gtrsim P^{1/t-1}|c|^2+\frac{m^2 U}{P^2}.             \tag{7}
$$
事实上 $T\le C_0P$，用 $\xi=1-s'/t$，
$d\nu\asymp \xi^{1/t}d\xi$ 在 $0\le\xi\le1/2$；
$f_p=[P+(1-P)\xi]^{-1},\ f_u=[T+(1-T)\xi]^{-1}$。
取 $\xi\in[P,2P]$ 及 $[\varepsilon T,2\varepsilon T]$，
$\varepsilon=1/[16(1+C_0)]$。在各区间用 $f_p^2d\nu$ 取均值，
记质量 $M_i$、$f_u$ 均值 $v_i$。则
$$
 M_1\asymp P^{1/t-1},\quad M_2\asymp T^{1+1/t}/P^2,\quad
 v_2\asymp1/T,\qquad r_0=v_1/v_2\le1-c_0,\quad r_0\lesssim T/P .
$$
这些界仅用两区间的距离和 $T\le C_0P$，故
$M_2\lesssim M_1,\ M_1 r_0^2\lesssim M_2$。
由 Jensen，左边至少为
$M_1|c-mv_1|^2+M_2|c-mv_2|^2$。
解出 $c=[(c-mv_1)-r_0(c-mv_2)]/(1-r_0)$ 和
$mv_2=[(c-mv_1)-(c-mv_2)]/(1-r_0)$ 即得 (7)，用 $T^{1/t-1}=U$。

若 $msY_s\le1/2$，则 $c_s\gtrsim1/\log L$。
若 $msY_s>1/2$，由 $Y_s^2\le P^{1/t-1}U$，
$m^2U/P\gtrsim P^{-1/t}\ge1$。
所以 (7) 在两种情形都给
$$
       Q_*'(s)\gtrsim\frac L{W_0}
                  \left(\frac a{(\log L)^2}+B_0\right),
$$
因 $P^{1/t}\ge\beta\gtrsim a$。
在 $[\max(s_0,1-W_0),1]$ 积分，用
$\min\{1-s_0,W_0\}/W_0\asymp\gamma/W$，得 (6)。

## 3. 狭窗 Taylor 与两种外尾

记 $\xi=(\lambda-\beta)/d$，$Q(\beta)=Q_*(s_0)$。
在 $|\xi|\le L^{-4}$ 的有效区间，直接有
$$
   Q(\lambda)=Q_*(s_0)+D_1\,[G_t(\lambda)/H_0-1]
            + O_*(1)(1+B_0)\xi^2,\qquad
                   |D_1|\le O_*(1)(1+B_0).                  \tag{8}
$$
给出一致性细节，特别是不容许漏掉 $t$ 因子。
下述各导数均对 $\xi$，最高二阶。由 $td/\beta=O(L^2)$，
$\lambda^t\asymp\beta^t\asymp ab$，其导数至多 $O_*(1)\lambda^t$。
故 $R_\lambda=W+(1-W)\lambda^t\asymp W$，其导数至多
$O_*(1)R_\lambda$；$r'=R_\lambda^{1/t}$ 的导数至多 $O_*(1)/t$。
因 $R_\lambda/\lambda^t\ge1+c$，$r'-\lambda\gtrsim \lambda/t$，
所以 $(1-\lambda)/(r'-\lambda)=q_\lambda$ 及其导数都是
$O_*(1)$，用 $1-\lambda\asymp d$、$t d=L$ 和 $\lambda^{-1}=O(L)$。
对 $f_{r'}$ 求导至多是 $O_*(1)f_{r'}$，故 $mY_\lambda$ 连同导数
至多为 $O_*(1)\sqrt{B_0}$，由
$\|f_{r'}\|^2=R_\lambda^{1/t-1}\lesssim1/W_0$。
在 L13lb (5) 末项中用
$(1-\lambda)t\lesssim L,\ f_{r'}\le1/W_0$，
可连同导数控制为 $O_*(1)B_0$；
其中 $b_\lambda$ 及其导数有界，见 L13lb (7) 后的估计。
于是 $Q$ 及两阶导数都不超过 $O_*(1)(1+B_0)$。
又 $G_t(\lambda)/H_0$ 一阶导数在零点 $\asymp1$，二阶导数有界，
消一次项即得 (8)。

在 $|\xi_j|>L^{-4}$ 的列上，L13lb (7) 给
$\sum_{\rm out}\pi_j(1+b_j)\lesssim L^8\gamma$。
(8) 对内窗求和，用 $\sum\pi_j[G_t(\lambda_j)/H_0-1]=\gamma$
和 (7) 的二次界，得到
$$
 \sum_j\pi_j Q(\lambda_j)
 \le Q_*(s_0)+O_*(1)\gamma(1+B_0)
                  +\sum_{\rm out}\pi_jQ(\lambda_j).          \tag{9}
$$

对 $|\xi|>1/4$，(5) 第二式及 L13lb (7) 直接给此段贡献
$\lesssim(\gamma/W)(1/L+L W_0 B_0)$。
对 $L^{-4}<|\xi|\le1/4$，有 $1-\lambda\gtrsim d$，故
$R_\lambda\le e^{-c'L}$，$t(1-r')\gtrsim L$。此处
$$
 q_\lambda-1=\frac{(1-W)[r',\lambda]z^t}{W G_t(r')}
         \le\frac{t(r')^K}{W G_t(r')}=\frac{\mathfrak n}{W},
$$
最后用 $t(1-r')(r')^K/(1-(r')^t)\lesssim
t(1-r')\exp[-K(1-r')]$，其中 $t(1-r')$ 即使无多项式上界也无妨。
由 (5) 第一式，该段总贡献至多
$(\gamma/W)(\mathfrak n+O_*(1)W_0 B_0)$。
代回 (9)，再用 $W,W_0=\mathfrak n$，得
$$
 \sum_j\pi_j Q(\lambda_j)-Q_*(s_0)
       \le\frac{\gamma}{W}\,[O(1/L)+\mathfrak n B_0].
$$
这可由 (6) 吸收，因为 $La\gtrsim1$。故
$\sum_j\pi_j Q(\lambda_j)\le Q_*(1)$，包括 $\gamma=0$。
由 L13lb (5) 第一行及
[L08ra](L08ra-shifted-center.md) 经 [勘误](L08ra-erratum.md)
的严格单中心余量即证 (1)。在此证明中，所有斜率切分只用于估计，
并未改变 L13k 的权 $b_j$。
