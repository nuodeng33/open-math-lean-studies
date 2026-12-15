# L08i：正定铅笔的小复盘与带权二、三阶迹估计

**目标。** 本稿只证 [L08j](L08j-all-orthogonal.md) 需要的解析工具。固定 $t>4$，令
$$
 \phi(H)=\operatorname{tr}H^t/t,\quad
 \nu=(t-2)/2,\quad \beta=(t-3)/2,\quad q=2t/(t-1),\qquad
 W_a(H,D;p)=\|H^aD\|_p+\|D H^a\|_p .
$$
$\|\cdot\|_p$ 为 Schatten 范数；所有幂为主支。矩阵尺寸任意有限，不要求统一谱隙。称矩阵解析族 $H(\zeta)$ **可用**，若在固定圆盘 $|\zeta|<r$ 上 Hermitian 实部严格正，在实直径上为正定 Hermitian 矩阵。所有隐常数及缩小后的盘只依赖 $r,t$，与族和尺寸无关。

在某个固定小盘上有以下估计（$X,Y$ 表可用族在同一 $\zeta$ 处的值；$D,E$ 为任意同阶矩阵）：
$$
 \begin{aligned}
 |D^2\phi_X[D,E]|&\lesssim W_\nu(X,D;2)W_\nu(X,E;2),\\
 |D^3\phi_X[D,D,D]|&\lesssim W_\beta(X,D;q)^2\|D\|_t,\\
 W_\beta(X,D;q)&\lesssim W_\nu(X,D;2)^{(t-3)/(t-2)}\|D\|_t^{1/(t-2)}.
 \end{aligned}\tag{1}
$$
$D^j\phi$ 表示解析 Fréchet 微分，乘积中不取复共轭。另若某一 $\zeta$ 处、$H=X-Y$ 满足
$$
 \|H\|_t\le N,\qquad W_\nu(Y,H;2)\le N^{t/2},
$$
则该处有
$$
 \|X^\nu-Y^\nu\|_{t/\nu}\lesssim N^\nu,\qquad
 W_\nu(X,H;2)\lesssim N^{t/2} .\tag{2}
$$
可在这两个输入界中容许固定乘法常数，相应放大 $N$ 即可。经典证明，未 Lean，不主张这些通用工具首创。

## 1. 虚幂在小盘上有任意小的指数增长率

对任意给定 $\eta>0$，可取只依赖 $r,\eta$ 的同心小盘，使一切可用族都有
$$
                    \|X^{iu}\|_{\rm op}\le e^{\eta |u|},\qquad u\in\mathbb R .\tag{3}
$$
先证原盘的 $\pi/2$ 版本。$T=(I-X)(I+X)^{-1}$ 为严格压缩，因为 $\operatorname{Re}X\succ0$。对多项式 $p$，$\|p(T)\|\le\max_{|w|=1}|p(w)|$：取等距扩张
$$
       U(v_0,v_1,\ldots)=(T v_0,(I-T^*T)^{1/2}v_0,v_1,\ldots).
$$
各 $U^j$ 压回首坐标等于 $T^j$。将 $\sum_{j=0}^{m-1}e^{-ij\theta}U^j v$ 乘 $p(e^{i\theta})$，比较 Parseval 等式；频率 $-j$ 对 $0\le j<m-\deg p$ 的系数是 $U^j p(U)v$，故
$(m-\deg p)\|p(U)v\|^2\le m\max|p|^2\|v\|^2$，让 $m\to\infty$ 即得。以径向逼近和幂级数将该界用于 $w\mapsto((1-w)/(1+w))^{iu}$，在单位盘内其模至多 $e^{\pi |u|/2}$。这就证明了原盘界。

在实直径上虚幂范数等于一。对任意单位向量对测试 $H(\zeta)^{iu}$ 的矩阵元，在半径 $r/2$ 的上半圆盘用对数模的次调和估计；圆弧的调和测度为
$$
          \frac2\pi \arg\frac{r/2+\zeta}{r/2-\zeta},
$$
在原点附近为 $O(|\zeta|/r)$。这是边界在直径上为零、弧上为一的有界调和函数，两个端点不影响调和测度。下半圆盘同理。因此取小盘即得 (3)。

## 2. 差商按对数比作 Fourier 分离

用 $[x,y]$、$[x,y,z]$ 表示一、二阶差商，重合点取连续值。以下先看正标量。对 $d>0,\ \tau\in\mathbb R$，有
$$
 [x,y]a^{d+1+i\tau}
 =x^{d+i\tau}+y^{d+i\tau}
          +(x^d+y^d)y^{i\tau}\,h_\tau(\log(x/y)),\quad
 h_\tau(u)=\frac{e^{(d+i\tau)u}-e^u}{(e^u-1)(e^{du}+1)} .\tag{4}
$$
记号 $[x,y]a^\lambda$ 指对函数 $a\mapsto a^\lambda$ 取差商。取只依赖 $d$ 的小条带，$h_\tau$ 解析，零点处可去，且在稍窄闭条带上
$$
 |h_\tau(u)|\lesssim_d e^{C_d|\tau|} e^{-c_d|\operatorname{Re}u|}.
$$
两端直接比指数，原点附近用分子的一阶导数。故有
$h_\tau(u)=\int_{\mathbb R}\widehat h_\tau(s)e^{isu}\,ds$，
$|\widehat h_\tau(s)|\lesssim_d e^{C_d|\tau|}e^{-c'_d|s|}$，由 Fourier 反演及将积分线向相应半平面平移即得。

对 $d>1$ 置
$$
 B(x,y,z)=[x,y,z]a^{d+2}
            -\sum_{\{i,j\}}[x_i,x_j]a^{d+1}+\sum_i x_i^d,\qquad
 (x_1,x_2,x_3)=(x,y,z)
$$
（求和遍历三个无序指标对）。若任一变量为零，则 $B=0$，因为 $[x,y,0]a^{d+2}=[x,y]a^{d+1}$。函数
$$
       h(u,v)=B(e^u,e^v,1)/(e^{du}+e^{dv}+1)
$$
在某个小双条带解析且具有指数衰减。确实在足够窄的公共正轴扇区内，分母模控制三项绝对值之和。按最大模缩放到一后，各差商有一致有界的一阶导数：例如
$$
 [x,y,z]a^{d+2}
  =(d+1)(d+2)\int_{\lambda,\mu\ge0,\ \lambda+\mu\le1}
       (\lambda x+\mu y+(1-\lambda-\mu)z)^d\,d\lambda\,d\mu .
$$
此式由两次积分直接得到，$d>1$ 允许一路到零。将最小模的变量改成零可知商的模至多常数乘最小模与最大模之比，故衰减至少为
$C_d\exp(-(|\operatorname{Re}u|+|\operatorname{Re}v|)/2)$。同样有 Fourier 反演，
$$
  h(u,v)=\int_{\mathbb R^2}\widehat h(a,b)e^{i(au+bv)}\,da\,db,\quad
               |\widehat h(a,b)|\lesssim_d e^{-c_d(|a|+|b|)}.\tag{5}
$$

## 3. 从标量分离到矩阵估计

只用有限多个 $d$，将 (3) 中 $\eta$ 取得小于 (4)、(5) 所有 Fourier 衰减率的四分之一。以下公式先在实 $\zeta$ 用谱分解，再按解析性延拓；**不把复 $\zeta$ 时的矩阵当作正规矩阵**。

首先，$H=X-Y$，以 (4) 对 $d=\nu$ 使用两谱基恒等式
$$
 X^{t/2+i\tau}-Y^{t/2+i\tau}
 =\sum_{x,y} [x,y]a^{t/2+i\tau}\,\Pi_x H\Pi'_y ,
$$
$\Pi_x,\Pi_y'$ 分别是 $X,Y$ 谱投影。常规两项为 $X^{\nu+i\tau}H,\ H Y^{\nu+i\tau}$，其余是 Fourier 积分，算子项为
$$
 X^{is}\big(X^\nu H+H Y^\nu\big)Y^{i(\tau-s)} .
$$
按 (3)、(4) 该积分绝对且局部一致收敛于小盘，每个矩阵元解析，故由恒等定理在该盘完全成立。取 Hilbert–Schmidt 范数即
$$
 \|X^{t/2+i\tau}-Y^{t/2+i\tau}\|_2
       \lesssim e^{C|\tau|}(\|X^\nu H\|_2+\|H Y^\nu\|_2).\tag{6}
$$

同理在实直径，$\Pi_i$ 为 $X$ 谱值 $x_i$ 的投影，则
$$
 \begin{aligned}
 D^2\phi_X[D,E]&=\sum_{i,j}[x_i,x_j]a^{t-1}
                  \operatorname{tr}(\Pi_i D\Pi_j E),\\
 D^3\phi_X[D,D,D]&=2\sum_{i,j,l}[x_i,x_j,x_l]a^{t-1}
                  \operatorname{tr}(\Pi_iD\Pi_jD\Pi_lD).
 \end{aligned}
$$
从 $D\phi_X[D]=\operatorname{tr}X^{t-1}D$ 及逆矩阵 Cauchy 积分逐次微分即得。第一行用 (4) 的 $d=t-2,\tau=0$，第二行用 (5) 的 $d=t-3$ 并对其中两点项用 (4)。结果为有限项及绝对可积的分离形式，每项在某一谱位置有一个 $x_i^d$，另有各位置的纯虚幂；后者按 (3) 估计的总代价至多 $e^{2\eta|s|}$ 或 $e^{2\eta(|a|+|b|)}$。这些公式照样在小盘解析延拓。将 $X^d$ 分成两半，各给相邻的一个增量，例如三点项在迹循环后有
$$
 \operatorname{tr}\big(X^{i a} X^\beta D X^{i b}D X^{-i(a+b)}D X^\beta\big).
$$
二点项用 Hilbert–Schmidt 配对，三点项用 Hölder 指数 $q,t,q$。积分 (4)、(5) 中的指数权均可吸收，得 (1) 前两式。

## 4. 复插值及吸收

用以下三线形式：解析矩阵函数在竖带两边分别有 $S_{p_0},S_{p_1}$ 界 $B_0,B_1$ 且带内有界，则实插值点 $\lambda$ 有 $S_p$ 界 $B_0^{1-\lambda}B_1^\lambda$，$1/p=(1-\lambda)/p_0+\lambda/p_1$。直接在插值点取 Schatten 对偶单位支撑的 SVD，对其正奇异值 $\sigma$ 在标准带上换成 $\sigma^{p'((1-z)/p_0'+z/p_1')}$，零奇异值保持零，用双线性迹配对及标量三线即可。以下乘 $e^{z^2}$ 是为了吸收竖线上的指数增长；在固定实点只损失常数。

在 $0\le\operatorname{Re}z\le\nu$ 对 $e^{z^2}X^z D$ 及 $e^{z^2}D X^z$ 用 (3) 和三线，边界指数分别为 $t,2$，插值点 $\beta/\nu=(t-3)/(t-2)$ 对应 $q$。这给 (1) 末式。

最后令 $B=\|X^\nu-Y^\nu\|_{t/\nu}$。在 $0\le\operatorname{Re}z\le t/2$ 上对 $e^{z^2}(X^z-Y^z)$ 插值，左边算子范数有界，右边由 (6) 的 Hilbert–Schmidt 界及
$$
 \|X^\nu H\|_2\le\|Y^\nu H\|_2+B\|H\|_t
$$
控制于 $O(N^{t/2}+BN)$。故
$$
                    B\lesssim(N^{t/2}+BN)^{2\nu/t}.
$$
若 $N=0$ 显然，否则除以 $N^\nu$，因 $2\nu/t<1$ 得 $B\lesssim N^\nu$。将同一乘积估计用于左右两侧得到 (2)。证毕。

