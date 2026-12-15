> **已弃用部分原证：请先读 [L13k 勘误](L13k-erratum.md)。下文保留历史原稿供对照；(3) 漏整体因子 a，(2) 全参数口径及 §4 原逐列粗界撤回。主分母按勘误 (2′) 处理。**

# L13k：大实指数的负预算吸收与纯标量分摊

**位置。** 接 [L13j](L13j-moving-projection-target.md)。用同一组列权，将该稿的二维靶式 (4) **充分地**降为一个显式标量平均 (6)。本稿严格证明该标量式在两个谱比端部有一致余量；[L13k-a](L13ka-diagonal-spectral-jet.md) 另证在谱比 $1$ 的邻域亦然。剩余两个中间紧区尚需检验。这些是谱比，不是两行夹角。**尚未由此证明 $p\ge9/5$ 的一般近正交下界**，更未证明原题。

设实 $K\ge8,\ t=K+1,\ \theta=1/t,\ \eta=K/t,\ p=2t/(t+1)$。$K\ge8$ 是下面一组不等式的证明门槛，并非原下界的必要条件。固定 $K$，参数 $(a,\sigma)$ 属于 $(0,1]\times(0,1)$ 中的任意给定紧子集。全部严格常数只依赖这些参数界，可在 $K$ 的有界闭子区间一致。不取块维数、列数、正列质量下限或非零谱隙。经典证明，未 Lean，未主张首创。

## 1. 记号与全区间的同一组分配

沿用 L13j 的 $G_s(x)=(1-x^s)/(1-x)$、$B(s)$、$\mathcal M$、$\mathcal A$；连续取可去奇点。本稿 $C$ 是数，不是交叉矩阵。写
$$
 \begin{aligned}
 &G=G_K(a),\quad b=a^K,\quad g=G+\sigma b,\quad
 m=\sigma b/g,\quad E=m(1-\sigma),\\
 &Z=ag,\quad \omega=aG'_K(a)/G,\quad
 C=1+R_*=1+(1-m)\omega+Km,\quad
 \lambda_0=Z/(1+Z),\quad H_0=G_t(\lambda_0).
 \end{aligned}
$$
取 $\pi_j>0,\ \sum\pi_j=1,\ z_j>0,\ \sum\pi_j/z_j\le(1+\epsilon)/Z$，其中 $\epsilon\ge0$ 一致充分小。设
$$
 \lambda_j=\frac{z_j}{1+z_j},\quad G_j=G_t(\lambda_j),\quad
 H=\sum\pi_j G_j,\quad b_j=G_j/H,\quad
 1+r_j=C b_j,\quad m_j=m b_j,\quad e_j=E b_j .
 \tag{1}
$$
这是统一分配，不按谱值改权。$G_t(x)=t\int_0^1(1-s+sx)^K ds$ 递增凸；$1/(1+v)$ 关于 $v=1/z$ 递减凸。故
$$
          t\ge H\ge G_t(Z/(1+Z+\epsilon))\ge H_0-O(\epsilon).
$$
下一节证明两个严格预算
$$
             H_0>C+K m,\qquad H_0>C+K E+t a\sigma m .
 \tag{2}
$$
它们对 $H$ 也成立，余量一致。因此 L13j (1) 成立：两个均值立即可得，$1+r_j-e_j=(C-E)b_j\gtrsim1$，而
$$
 \frac{z_j-r_j}{1+z_j}=1-C(1-\lambda_j^t)/H
             \ge(\lambda_j+D_0(1-\lambda_j))^t
$$
可取小的统一 $D_0>0$，因为右边与 $\lambda_j^t$ 的差不超过 $tD_0(1-\lambda_j)$。

## 2. 预算证明

写 $\zeta=a+1/g,\ r=\sigma/g,\ \lambda=1-r,\ R(s)=(1-s)/(1-s^\eta)$。此段 $\lambda$ 不是 $\lambda_j$。L13j (8) 后的仿射斜率式给
$$
 \frac{H_0-C-K E}{bg}
     =t\{\lambda^2 R'(a^t)+r^2\}-\zeta^{-K}.
 \tag{3}
$$
亦可代 $H_0=1+Z-Z^t/(1+Z)^K$ 直接核对。两个目标分别等价于 (3) 右侧大于 $K r^2$ 和 $ta r^2$。

先看 $a\le1/2$。$\lambda$ 的最小值与 $\zeta$ 的最小值均在 $\sigma=1$ 达到，分别为 $aG/G_t(a)$、$\zeta_*=(1-a^{t+1})/(1-a^t)$。在此点 $tR'(a^t)\lambda\ge 1-\lambda$，因
$$
 tR'(a^t)=\frac{a^K-t+K/a}{(1-a^K)^2},
 \qquad aG\,t R'(a^t)-1
 =\frac{K-1-Ka+a^K}{(1-a)(1-a^K)}\ge0 .
$$
故 $t\lambda^2 R'+(1-\lambda)^2$ 随 $\lambda$ 在所需区间不减；其最小值是
$$
        \frac{1+(K-2)a-Ka^2+a^{K+2}}{(1-a^t)^2}>1\ge\zeta^{-K}.
$$
即第一条；因 $ta<K$ 也有第二条。

在 $1/2\le a\le1$，证明更强的 $t\zeta^K \lambda^2 R'(a^t)>1$。仍只须取 $\sigma=1$；此时左边为
$$
 F(a)=N(a)\frac{(1-a^{t+1})^K}{(1-a^t)^{K+2}},\qquad
 N(a)=a(K-ta+a^t).
$$
$F(1/2)>1$，因 $N(1/2)\ge(K-1)/4$，而
$F(1)=K(1+1/t)^K/(2t)>1$：两正因子 $K/t$、$(1+1/t)^K$ 都随 $K$ 增，且 $K=8$ 时为 $4\cdot 10^8/9^9>1$。

下面排除中间内极小。对 $a\ne1$ 写
$$
 \mathscr P=a\frac{F'}F\,N(1-a^t)(1-a^{t+1}).
$$
按升幂列出 $\mathscr P$ 的指数及系数：
$$
 \begin{array}{c|rrrr}
 \text{指数}&1&2&K+2&K+3\\
 \text{系数}&K&-2t&K^3+3K^2+2K+2&-2Kt(t+1)\\
 \text{指数}&K+4&2K+3&2K+4&2K+5\\
 \text{系数}&t(K^2+2K+2)&K(K+2)&-2t^2&Kt
 \end{array}
$$
此表直接由对数导数通分给出；右端的广义多项式在一以上仍按该实幂表定义，无须延拓分数次负底。符号至多六次变化。因 $N$ 在 $1$ 恰二阶零，且 $F'/F$ 在 $1$ 的极限为 $(4-K)/6<0$，$\mathscr P$ 在 $1$ 恰四阶零且两旁为负。零端和无穷端均正，故广义 Descartes 规则（见 [L13e](L13e-stieltjes-transfer.md) §2）给出 $(0,1)$ 内唯一根、另一个在 $1$ 以上。于是 $(0,1)$ 的导数只能从正变负，所需区间取最小于端点。由 (3) 即得 (2)。

**为何只是现有门槛。** 本段用的加强式在 $K=7,a=1,\sigma=1$ 的端点为 $7(9/8)^7/16<1$，由连续性在邻近内点也不成立。这是加强预算的界限，不是对标量式 (6)、L13j (4) 或 MI-01 的反例。

## 3. 用一份标量平均替代二维分摊

令 $X=x/y>0,\ \Delta=|X-1|/(1+X)$，$L=\sigma+\eta(1-\sigma)X$，
$\tau_j=m_j X^K$，对 L13j (2) 的权 $Y_j$ 作如下转移：
$$
 \begin{aligned}
 \widetilde Y_j&=Y_j-t\tau_j L/(1+z_j)
       =\lambda_j^t X^t+(1-\lambda_j^t)W,\\
 H W&=(H-C-K E)X^t-t\sigma m X^K+C-E\\
    &=(H-C-Km)X^t+(C-m)+\sigma m(K X^t-t X^K+1).
 \end{aligned}
 \tag{4}
$$
末括号关于 $X$ 在 $1$ 取最小值零，故 (2) 给 $W\asymp 1+X^t$。令 $\widetilde H_j$ 为 L13j (2) 中把 $Y_j$ 换成 $\widetilde Y_j$ 得到的矩阵。$B(s)$ 递增且凹：按 L08q §2，$B(s)=\theta^2/b(s)-\theta(s-1)$（此 $b(s)$ 是该稿的积分，不是常数 $a^K$），$1/b(s)$ 由 Stieltjes 积分与 Cauchy–Schwarz 有二阶导非正，且 $B(s)\sim s^\theta$，所以在正轴递增。因此
$$
 H_j[v_j]\ge\widetilde H_j[v_j]+\tau_j L|\psi_j|^2,
 \qquad v_j=(\xi_j,\psi_j)^{\mathsf T}.
$$
定义
$$
 \begin{aligned}
 c(s)&=t\,\frac{s^\theta-1}{s-1},\qquad P_0(s)=B(s)+\theta(s-1),\\
 \widetilde d_j&=(1+z_j)\widetilde Y_j^\theta-z_j X,\qquad
 f_j=(1,-\tau_j)^{\mathsf T},\\
 F_j(X)&=f_j^{\mathsf T}\widetilde H_j^{-1} f_j
   =\frac{(1-\tau_j c(\widetilde Y_j))^2}{\widetilde d_j}
      +\frac{\tau_j^2}{(1+z_j)P_0(\widetilde Y_j)} .
 \end{aligned}
 \tag{5}
$$
逆式由 L08q (5)，亦可直接配方。要证的单标量充分条件是
$$
 \boxed{\qquad
  \sum_j\pi_j F_j(X)\le G_K(aX)/g-c_*(1+X)^{K-1}\Delta^2 ,
             \qquad X>0,\quad c_*>0 .\qquad}
 \tag{6}
$$
以下证明为何 (6) 蕴含 L13j (4)，且不丢掉等谱附近的二阶量。

确有统一正下界
$$
 \widetilde H_j[v]\gtrsim (1+X)|\xi|^2+(1+X^t)|\psi|^2 .
 \tag{7}
$$
记 $\mathfrak G_t(c,d)=(c^t-d^t)/(c-d)$，同点取导数。由 (4)，
$$
 \frac1{\widetilde d_j}=\frac{\mathfrak G_t(\widetilde Y_j^\theta,\lambda_j X)}
                                {G_j W}\lesssim\frac1{1+X}.
 \tag{8}
$$
又 $\widetilde Y_j\gtrsim X^t$，$P_0(s)\asymp1+s$、$c(s)\lesssim(1+s)^{-\eta}$，故
$\widetilde H_j[v]=\widetilde d_j|\xi|^2+
 (1+z_j)P_0(\widetilde Y_j)|\psi-c(\widetilde Y_j)\xi|^2$ 给 (7)。

设 $v_*=(\xi_*,\psi_*)^{\mathsf T}=\sum\pi_j\mathrm{diag}(1,b_j)v_j$，
$D=\sum\pi_j F_j,\ A=G_K(aX)/g,\ \alpha=(\xi_*-mX^K\psi_*)/D$。按 L13j (5) 的秩一分解，第二个对角项由 $\sum\pi_j\tau_j L|\psi_j|^2$ 的加权 Jensen 支付，第一项用 $\sum\pi_j f_j^{\mathsf T}v_j=D\alpha$ 配方：
$$
 \sum\pi_j H_j[v_j]-\mathcal M[v_*]
   \ \ge\ \sum\pi_j\widetilde H_j[v_j-\alpha\widetilde H_j^{-1}f_j]
                         +D(1-D/A)|\alpha|^2 .
 \tag{9}
$$
在远离 $X=1$ 处，(6) 保证 $1-D/A\gtrsim1$，故右边控制 $\sum\pi_j\widetilde H_j[v_j]$，由 (7) 即控制 $\mathcal A[v_*]$。在 $X=1$ 处，$\widetilde Y_j=1-tm_j/(1+z_j)$，故
$$
     \widetilde H_j^{-1}f_j=(1,1)^{\mathsf T},\qquad
           F_j(1)=1-m_j,\qquad D(1)=A(1)=1-m.
$$
由 (4)、(8) 和 L08q §4 的逆阵公式，在 $X=1$ 附近，各 $\widetilde H_j^{-1}f_j$ 与 $F_j$ 的前三阶导一致有界，包括 $\lambda_j$ 趋 $0,1$，因为 $\widetilde Y_j$ 此处在正紧集，(8) 无小分母。因此 $D\gtrsim1$，右边控制 $\Delta^2|\alpha|^2$，也控制
$\sum\pi_j (|\xi_j-\alpha|^2+|\psi_j-\alpha|^2)$，同样得到 L13j (4)。这一段允许任意非零列数，以同一组 (1) 处理所有 $X$。

## 4. 大谱比端部

在 $X\to\infty$，(4) 中 $\widetilde Y_j/X^t$ 与
$(z_j-r_j-K E b_j)/(1+z_j)$ 的差一致趋零，后二者有统一正下界。由
$P_0(s)\sim \theta s$、(8) 与 $\tau_j c(\widetilde Y_j)=O(1)$ 得
$$
 \frac{F_j(X)}{X^{K-1}}
       =\frac{t m^2 b_j^2}{z_j-r_j-K E b_j}+o(1)
       \ \le\ \frac{t m^2 b_j}{H-C-K E}+o(1).
$$
后式用 $1+z_j\ge G_j=H b_j$。按 $\pi_j$ 求和，用 (2) 有
$$
  \frac{t m^2}{H-C-K E}< \frac{a^{K-1}}{g}
     =\lim_{X\to\infty}\frac{G_K(aX)}{g X^{K-1}}
$$
且有统一严格差。所以存在 $X_+>1$，对全部 $X\ge X_+$ 都有 (6)。

## 5. 小谱比端部：一条同时处理两种均值的切线

本段所用的切线本身只需实 $K\ge2$。写 $v=1/z=(1-\lambda)/\lambda$，
$$
 h(v)=\frac{1-\lambda}{(1-\lambda^t)^\theta}
   =\frac{(1-\lambda)^\eta}{G_t(\lambda)^\theta},\qquad J(v)=G_t(\lambda).
$$
若 $v_0>0,\ \beta=(1+v_0)^{-1},\ h_0=h(v_0),\ J_0=J(v_0)$，则
$$
 \frac{h(v)}{h_0}+\theta\frac{J(v)}{J_0}
 \le1+\theta+\eta\frac{\beta^2}{1-\beta}(v-v_0).
 \tag{10}
$$
确实令 $P=(1-\lambda)/(1-\beta)$、$Q=G_t(\lambda)/G_t(\beta)$，
$h/h_0=P^\eta Q^{-\theta}\le\eta P+\theta/Q$。故只须
$$
        Q+1/Q-2\le K\frac{(\beta-\lambda)^2}{\lambda(1-\beta)} .
$$
当 $\lambda\ne\beta$，记 $D=[\lambda,\beta]G_t$ 为一次差商。恒等式
$(1-\beta)D=G_t(\lambda)-[\lambda,\beta]x^t\le G_t(\lambda)$
中 $[\lambda,\beta]x^t$ 指函数 $x\mapsto x^t$ 的差商。又由 $G_t$ 的凸性，
$$
  \lambda D\le [1,\beta]G_t
    =\frac{t-G_t(\beta)}{1-\beta}\le K G_t(\beta),
$$
因为 $G_t(\beta)=1+\beta G_K(\beta)\ge1+K\beta^t$。两界相乘即得。

取 $v_j=1/z_j,\ v_0=(1+\epsilon)/Z$，则 $H\ge J_0$，由 (10)
$$
 \sum\pi_j h(v_j)\le h_0[1-\theta(H/J_0-1)]
                           \le h_0(J_0/H)^\theta.
$$
在 $X=0$，(5)、(8) 按连续延拓给
$$
 \sum_j\pi_j F_j(0)=(H/(C-E))^\theta\sum\pi_j h(v_j)
               \le (1-\beta)^\eta/(C-E)^\theta .
$$
在 $\epsilon=0$，最后一项是 L13j 的 $H_*^{-1}$ 在 $X=0$ 时的左上元，严格小于 $1/g$：由该稿 (6) 及 $\mathcal M(0)=\mathrm{diag}(g,0)$，在此端 $\mathcal A(0)\succ0$。由紧性小的 $\epsilon$ 仍有统一严格差。式 (8) 在此端即使与 $\lambda_j\uparrow1$ 同时发生仍连续，因为 $\mathfrak G_t(0,0)=0$；$P_0(s)$ 在 $s=0$ 也有正极限。因此存在 $0<X_-<1$，当 $0<X\le X_-$ 时一致有 (6)。

**剩余义务。** 还须在 $[X_-,X_+]$ 上验证同一组 (1) 的 (6)。[L13k-a](L13ka-diagonal-spectral-jet.md) 给出一个中心邻域，故只剩左右两个远离 $1$ 的紧区。未封口之前，这是大指数下的标量化与端部控制，不是该指数段原猜想的完整证明。
