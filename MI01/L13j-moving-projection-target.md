# L13j：移动谱投影的全指数单中心界，以及更弱的二维分摊靶式

**已证与未证。** 固定 $3/2\le p<2,\ q=p/(p-1),\ K=2/(q-2)\ge2,\ t=K+1,\ \theta=1/t,\ \eta=K/t$。对 [L13f](L13f-net-negative-shorter-row.md) 余下的**净负在长行**、行长比属正紧集、行余弦充分小的分支，给出：

* 一个不要求 $K$ 接近整数的、全尺度严格的**单中心**二维下界，见 (6)；
* 把允许任意多个正斜率时的矩阵比较归结为实标量 $X>0$ 上的一个 $2\times2$ 矩阵分摊 (4)。这里可用的上靶是 (5)，比直接要求 [L08q](L08q-projected-trace-recovery.md) (6) 弱。说明如何保留所需的迹余量、恢复真实负试探、覆盖奇异处。

(4) 需要同一组分摊参数对所有 $X$ 同时成立；**本文不声称已为任意给定斜率证明 (4)**。单中心结论本身不增加 [L13g](L13g-transposed-saddle-harmonic.md) 的单正列范围。全指数不等于全夹角或全行长比。以下均为经典推导，未 Lean，未主张首创。

## 1. 确切的二维靶

沿用 L13f §1 的真梯度 $V$、组内配平和正负质量。按行交换使 $G$ 组净负，设
$$
 0<a=A/B\le1,\quad G=G_K(a),\quad
 G_\alpha(c)=\frac{1-c^\alpha}{1-c},\quad
 b=a^K,\quad \omega=aG'_K(a)/G,\quad
 \sigma=nG/b,\quad p_0=1+n .
$$
$G$ 作数时不指列组，所有可去奇点均用连续值。下设 $(a,\sigma)$ 在 $(0,1]\times(0,1)$ 的紧子集中；这对固定行长比紧界适用，因为 $n-v_{\rm act}$ 小时已有 [L13d](L13d-signed-zero-neighborhood.md)。写
$$
 \begin{aligned}
 &g=G+\sigma b=G p_0,\quad Z=ag,\quad z=1+1/Z,\quad R_*=(\omega+Kn)/p_0,\\
 &m=\sigma b/g=n/p_0,\quad E=m(1-\sigma),\quad \rho=E/(1+Z),\qquad d=\sigma\sqrt b/g,\\
 &w=(1+R_*)/(1+Z)-\rho,\qquad S_0=1-\rho-w=(Z-R_*)/(1+Z).
 \end{aligned}
$$
其中 $z$ 不是列斜率 $z_j$。L13d §2 保证 $S_0>0$，亦可由 (9) 直接看出。$w>0$。

保留的 $E$ 组正列有质量 $p_0\pi_j$、斜率 $z_j>0$，$\sum\pi_j=1$，$\sum\pi_j/z_j\le(1+O(k^2))/Z$；同组可有已配平的负列。选择实参数 $r_j,b_j$（$b_j$ 不指 $b=a^K$），要求
$$
 \begin{gathered}
 \sum\pi_j r_j=R_*,\qquad \sum\pi_j b_j=1,\qquad
 e_j=E b_j,\quad 0\le b_j\le C_0,\quad |r_j|\le C_0,\quad
 1+r_j-e_j\ge c_0>0,\quad
 z_j-r_j\ge\frac{(z_j+D_0)^t}{(1+z_j)^{t-1}},\quad 0<D_0<1 .
 \tag{1}
 \end{gathered}
$$
常数可依赖固定参数紧界、$p$。不限制 $z_j$ 的上、下端；$D_0$ 需要一致。设 $X=x/y>0$，这里 $x,y$ 是双谱值，$X$ 不指 L13f 的主形状。令
$$
 B(s)=\frac{(s^\theta-1)(s-1)}{s-1-t(s^\theta-1)},\quad B(1)=2/K,\quad
 Y_j=\frac{(z_j-r_j)X^t+1+r_j-e_j}{1+z_j},
 \qquad T_j=\mathrm{diag}(1,b_j).
$$
对 $v=(\xi,\psi)^{\mathsf T}$ 记 $H[v]=v^*Hv$，
$$
 H_j[v]=(1+z_j-z_j X)|\xi|^2+
 (1+z_j)\left\{B(Y_j)|\xi-\psi|^2+\theta(Y_j-1)|\psi|^2\right\}.
 \tag{2}
$$
$H_*$ 是将 $(z_j,r_j,e_j)$ 换作 $(Z,R_*,E)$ 的同一公式。由 L08q (5)、(9)，$H_j,H_*$ 正定；中心 (1) 最后条件取够小的 $D_0$ 即可。定义
$$
 \begin{gathered}
 u=aX,\quad j_0=u^{-t},\quad
 R(s)=\frac{1-s}{1-s^\eta},\quad D(s)=\frac{R(s)-1}{s^{\eta/2}},\quad
 \Delta=\frac{|1-X|}{1+X},\\
 \mathcal A[v]=(1+X)|\xi-\psi|^2+(1+X^t)\Delta^2|\psi|^2,\\
 \mathcal M=Z X
 \begin{pmatrix}
 R(j_0)-1 & -d X^{K/2}D(j_0)\\
 -d X^{K/2}D(j_0) & X^K(d^2R(j_0)+z\rho\eta)
 \end{pmatrix}.
 \tag{3}
 \end{gathered}
$$
本稿的额外**充分条件**是存在统一 $c>0$ 使
$$
 \boxed{\quad
 \mathcal L^{-1}\succeq\mathcal M+c\mathcal A,\qquad
 \mathcal L=\sum_j\pi_j T_j H_j^{-1}T_j ,
 \qquad 0<X<\infty .\quad}\tag{4}
$$
这是实对称二阶阵比较。$\mathcal L$ 正定由 $\sum\pi_j b_j=1$；按带权直和上的最小二次型，(4) 等价于对任意 $v_j$ 有
$\sum\pi_j H_j[v_j]\ge(\mathcal M+c\mathcal A)[v_*]$，其中 $v_*=\sum\pi_j T_jv_j$。若用逆向比较，须**保留** $c\mathcal A$，不能仅查下式的非严格版本：
$$
 \begin{aligned}
 \mathcal M
   &=\frac{g}{G_K(u)}
         \binom{1}{-mX^K}\binom{1}{-mX^K}^{\!\mathsf T}
       +\mathrm{diag}\big(0,mX^K[\sigma+\eta(1-\sigma)X]\big),\\
 \mathcal M^{-1}
   &=\mathrm{diag}\big(G_K(u)/g,0\big)
       +\frac{\binom{mX^K}{1}\binom{mX^K}{1}^{\!\mathsf T}}
                   {mX^K[\sigma+\eta(1-\sigma)X]} .
 \tag{5}
 \end{aligned}
$$
这由 $R(u^t)=u+1/G_K(u)=1+u^K/G_K(u)$ 和 $R(j_0)=R(u^t)/u$ 直接展开。特别 $\mathcal M(1)(1,1)^{\mathsf T}=(1,-\theta E)^{\mathsf T}$。第一项中 $G_K(u)/g$ 在左上而非右下；漏掉 $-ZX$ 或把 $\eta E X^t$ 误当常数都会改动靶式。

## 2. 单中心的解析解：把逆半区送回 $a^t\le1$

对全部上述紧参数，
$$
                  H_*-\mathcal M\succeq c_1\mathcal A,\qquad c_1>0.
 \tag{6}
$$
因此 L08q (6) 是较强的充分条件（其中误差取够小；$\Delta^2 H_*\lesssim\mathcal A$）。下面不使用 $K$ 的整数性。

置 $\ell=1/X,\ s=\ell^t,\ v=u^t,\ v_*=a^t,\ X_0=\ell/a,\ \lambda_0=1-\sigma/g$，这里 $0<\lambda_0<1$。注意 $Y_*=w+S_0/s=w+a^{-t}S_0v$。按 $(\xi-\psi,\psi)$ 顺序，将 $(H_*-\mathcal M)/(ZX)$ 写为
$\left(\begin{smallmatrix}L&M\\M&N\end{smallmatrix}\right)$。直接得到
$$
 \begin{aligned}
 L&=z\ell(1+B(Y_*))-R(j_0),\\
 M&=z\ell-R(j_0)+d X^{K/2}D(j_0),\\
 N&=z\ell[1+\theta(Y_*-1)]-z\rho\eta X^K
                   -(1+d^2 X^K)R(j_0)+2d X^{K/2}D(j_0).
 \end{aligned}
 \tag{7}
$$
关键在于仅在消去交叉块后走到**倒数自变量** $v$：
$$
 \begin{aligned}
 L/X_0&=az(1+B(Y_*))-R(v),\\
 M/X_0&=\lambda_0 [R(v_*)-R(v)],\\
 N/X_0&=\lambda_0^2 [R(v_*)+R'(v_*)(v-v_*)-R(v)].
 \end{aligned}
 \tag{8}
$$
核对：$R(j_0)=X_0R(v),\ R(j_0)-1=j_0(R(v)-1),\ v^\eta R(v)=R(v)-1+v$。于是
$$
 N/X_0=az(\eta+\theta Y_*)-\lambda_0^2 R(v)
         -2\sigma/g+(\sigma/g)^2(1-v)-z\rho\eta v/b.
$$
在 $v=v_*$，$N=M=0$ 由 (5) 与 $H_*(1)(1,1)^{\mathsf T}=(1,-\theta E)^{\mathsf T}$。仿射项斜率恒等式为
$$
 \frac{az S_0}{t a^t}
 =\lambda_0^2 R'(v_*)+
 \frac{\sigma^2+\eta\sigma(1-\sigma)/a}{g^2}.
$$
例如同乘 $tag^2$ 后左边为 $g(Z-R_*)/b$，代
$g\lambda_0=G[1-\sigma(1-a)]$、
$tR'(a^t)=(b-t+K/a)/(1-b)^2$ 和
$\omega=a/(1-a)-Kb/(1-b)$ 即得；$a=1$ 用连续性。

对严格凹函数定义
$$
 \mathcal T_F(c;s)=F(c)+
 \frac{(F(c)-F(s))^2}{F'(s)(c-s)-F(c)+F(s)}
$$
在 $c=s$ 取二阶延拓。记 $f(v)=v^\theta,\ z_*=(1-v_*^{1+\theta})/(1-v_*)$。由 $\mathcal T_f(Y;1)=1+B(Y)$ 与齐次性，
$$
 \begin{aligned}
 \frac{L-M^2/N}{X_0}
   &=\mathcal T_f\big((az)^t w+\nu v;(az)^t\big)
                         -\mathcal T_R(v;v_*),\\
 \nu&=z^t S_0
     =t(az)^K\left[\lambda_0^2 R'(v_*)+
             \frac{\sigma^2+\eta\sigma(1-\sigma)/a}{g^2}\right]>1.
 \end{aligned}
 \tag{9}
$$
确实 $az=a+1/g\ge a+1/G_t(a)=z_*$；设 $b'=R'(v_*)$，则方括号至少是 $\lambda_0^2 b'+(1-\lambda_0)^2\ge b'/(1+b')$，严格性即 [L13e](L13e-stieltjes-transfer.md) (2)。由该稿 (4) 和 §3 的双变量严格单调性，(9) 首行在 $0\le v<\infty$ 始终严格正（$v=v_*$ 用延拓）。这里用的是 **$v_*\le1$**，而非 $j_0$ 有界。

严格余量不能仅由开区间上的逐点正取得。$v\to\infty$ 时两个 $\mathcal T$ 项除以 $v^\theta$ 分别趋 $\nu^\theta$ 与 $1$，因 $R(v)\sim v^\theta$、分母线性增长；$v\downarrow0$ 时由 (9) 的严格端点。$R$ 在正轴有严格负二阶导（见 L13e §2），切线余差在 $v=v_*$ 为严格二阶，在零端有正值，在无穷端与 $v$ 可比。所有比较在紧参数集一致。故
$$
 L-M^2/N\gtrsim1+\ell,\quad
 N\asymp(\ell+\ell^{-K})\Delta^2,\qquad
 |M|\lesssim(1+\ell)\Delta,\qquad L\lesssim1+\ell .
$$
可先将 $N$ 略减固定比例，Schur 差仍控制 $1+\ell$；再乘回 $ZX$ 即为 (6)，$X=1$ 直接用连续性。

## 3. 只用弱靶式恢复列离散度和扰动

本节按 (4) 证明从标量分摊到积分的稳定性；$e_j$ 仍是 (1) 的量。设
$$
 \mathcal B=\sum_j\pi_j H_j[v_j]-\mathcal M[v_*],
 \qquad
 \mathcal V=\sum_j\pi_j H_j[v_j-H_j^{-1}T_j\mathcal M v_*].
$$
$\mathcal M\succeq0$，$\mathcal L^{-1}\succeq\mathcal M$ 给
$\mathcal M\mathcal L\mathcal M\preceq\mathcal M$，故
$$
 \mathcal V\le\mathcal B,\qquad
 \mathcal A[v_*]\lesssim\mathcal B,\qquad
 \Delta^2\sum\pi_j H_j[v_j]\lesssim\mathcal B .
 \tag{10}
$$
末式用 (5) 得 $\mathcal M[v]\lesssim(1+X)|\xi|^2+(1+X^t)|\psi|^2$。这里及以后常数也可依赖 (4) 的统一余量。

对 L08q (7) 的左侧，现有上界
$$
 C\left[\mathcal B+\sum\pi_j(1+z_j)\mathcal R_{Y_j}\right].
 \tag{11}
$$
为清楚起见说明为何不依赖其较强的 (6)：在该稿 §4 中把加帽向量改成 $H_j^{-1}T_j\mathcal M v_*$。远中心的 $\sum\pi_j H_j$ 由 (10) 控制；近中心 $\mathcal M$ 及一次导一致有界，且 $\mathcal M(1)(1,1)^{\mathsf T}=(1,-\theta E)^{\mathsf T}$，所以该稿 (13) 后两个映射仍有同一消项。由此在 $1/2\le X\le2$ 更有
$$
 \sum\pi_j\big(|\xi_j-\xi_*|^2+|\psi_j-\psi_*|^2+
                    |\xi_j-\psi_j|^2\big)\lesssim\mathcal B .
 \tag{12}
$$
确实此处 $H_j[v]\gtrsim |\xi|^2+|\psi|^2$，加帽映射两分量对 $X$ 导数有界，在 $1$ 将 $(1,1)^{\mathsf T}$ 原样输出。

为保留迹 Jensen 余量，取小的 $e>0$。在每个 $H_j$ 中将
$e_j\mapsto(1+eK)e_j$，得到 $H_{j,e}$、$Y_{j,e}$，留有 (1) 的正下界；$T_j,v_*$ 不变。把 (3) 中的非对角 $d X^{K/2}$ 换为 $d[(1-e)X^{K/2}+e]$，右下 $d^2 X^K$ 换为 $d^2[(1-e)X^K+e]$，$z\rho\eta X^K$ 换为 $(1-e)z\rho\eta X^K$，得 $\mathcal M_e$。有
$$
 \mathcal B_e:=\sum\pi_j H_{j,e}[v_j]-\mathcal M_e[v_*]
                   =\mathcal B+O(e)\mathcal B .
 \tag{13}
$$
证明如下。对 $s>0$，$|B'(s)|\lesssim s^{-\eta}$ 由两端展开和在 $1$ 的可去奇点可见。令
$d'_j=(1+z_j)Y_j^\theta-z_j X$，则由凹性
$$
 d'_j\ge D_0 X+\theta(1+r_j-e_j)Y_j^{-\eta}.
$$
所以
$(1+z_j)|B(Y_{j,e})-B(Y_j)|\lesssim e\,d'_j$；而
$d'_j(|\xi|^2+|\psi|^2)\lesssim H_j[v]$，由 L08q (5) 的第二式与
$d'_j\le(1+z_j)Y_j^\theta$。在 $X\notin[1/2,2]$，用 (10) 即可处理 $H$ 的差；$\mathcal M_e-\mathcal M$ 按绝对二次型由
$O(e)\{(1+X)|\xi|^2+(1+X^t)|\psi|^2\}$ 控制。后者也可从两次逆试探的各个非负阵对角得到：$X(R(j_0)-1)\lesssim1+X$，$(X+X^t)R(j_0)\lesssim 1+X^t$，$D(j_0)^2\le R(j_0)(R(j_0)-1)$。

近中心 $B$ 的差由 (12) 控制，余下 $H$ 的差是
$$
 -e\eta E\sum\pi_j b_j|\psi_j|^2
   =-e\eta E|\psi_*|^2-e\eta E\sum\pi_j b_j|\psi_j-\psi_*|^2 .
$$
由于
$-e\eta E|\psi_*|^2-(\mathcal M_e-\mathcal M)[v_*]
=O(e)\mathcal A[v_*]$，(13) 得证。最后这一消项可在
$(\xi_*-\psi_*,\psi_*)$ 中核对：左上为零，非对角为 $O(e)|X-1|$，右下除以 $e$ 为
$$
 -\eta E+ZX\{(X^K-1)d^2 R(j_0)+z\rho\eta X^K
                             +2d(1-X^{K/2})D(j_0)\}.
$$
其值和导数在 $1$ 都为零，因为 $Zz\rho=E$，且
$dD(a^{-t})-d^2R(a^{-t})=z\rho$。

取 $e$ 一致够小后，(11) 右侧可改为
$C[\mathcal B_e+\sum\pi_j(1+z_j)\mathcal R_{Y_{j,e}}]$。直接重用 L08q (12)–(13) 即可：中心附近由 (10)、(12) 和未扰动的加帽向量得
$\sum\pi_j(1+z_j)|\psi_j-c(s_j)\xi_j|^2\lesssim\mathcal B$
（$s_j=Y_j+e_j/(1+z_j)$ 是未删份额的权）。这个量与 $e$ 无关，故 (13) 代 $Y_{j,e}$ 同样适用；远中心 $H_{j,e}$ 与 $H_j$ 一致可比。

## 4. 由 (4) 回到矩阵，为什么先取奇异值投影

采用 L13f (3) 的主式 $\mathcal E$。正形状已固定，包罚极小后固定真实对偶阵，负列共用 (4)（指 L13f 的式号）的最优试探 $D_{\rm neg}^*$；不把负槽范数任意改成一。置
$$
 X_P=P^{K/2},\quad Y_Q=Q^{K/2},\quad U=(D_{\rm neg}^*D_{\rm neg})^{1/K},
 \quad M_0=\sigma Q+(1-\sigma)U,\qquad
 \mathcal A_x^{\rm op}=\ell_x+n x^K M_0^{-1},
$$
这里 $\ell_x$ 是 L13f 中的核，非 §2 的谱比 $\ell$。先假设 $P,Q\succ0$ 和所有 $N_j$ 可逆；$N_j$ 是保留正列的弱槽。$F(N)=\operatorname{tr}|N|^q$，$\bar N=\sum\pi_j N_j$。对 $C_x$ 配方，保留
$$
 \mathcal C=\sum_x\|(C_x-C'_x)(\mathcal A_x^{\rm op})^{1/2}\|_2^2,\qquad
 C'_x=p_0\bar N_xY_Q(\mathcal A_x^{\rm op})^{-1}.
$$
“配方”只是代数分解，$U$ 仍按给定 $C$ 决定。由 L13f (3)–(4)，余下交叉项为
$-p_0^2\sum_x\bar N_xY_Q(\mathcal A_x^{\rm op})^{-1}Y_Q\bar N_x^*$。

先保留非负量
$$
 \mathcal J_e=\theta e\,n(1-\sigma)
       \operatorname{tr}(U^t+KQ^t-tQ^K U)
             \asymp\|U^{t/2}-Q^{t/2}\|_2^2 .
$$
两端比较用双谱基的一阶余差，常数允许依赖固定的 $e$。则由
$p_0R_*=\omega+Kn$、$p_0 E=n(1-\sigma)$，上段以外的主式除以 $p_0$ 后精确为
$$
 \begin{aligned}
 &\sum_j\pi_j\big\{\theta(z_j-r_j)\operatorname{tr}P^t+
       \theta[1+r_j-(1+eK)e_j]\operatorname{tr}Q^t\\
 &\hspace{26mm} +(1+z_j)\eta F(N_j)-z_j\operatorname{tr}P N_j N_j^*\big\}
       +\theta E\operatorname{tr}\big[(1-e)U^t+et\,Y_Q U Y_Q\big].
 \end{aligned}
 \tag{14}
$$
例如右侧纯幂总预算在加回 $\mathcal J_e$ 并乘 $p_0$ 后恰是
$\theta[(1+\omega+Kn+n\sigma)\operatorname{tr}Q^t+n(1-\sigma)\operatorname{tr}U^t]$。

现在先用 L08q (1) 的具体收缩
$\mathcal P_Q N_j$，$\bar H=\sum\pi_j b_j\mathcal P_Q N_j$ 仍为收缩。
(14) 末项可下估为同一迹内左右夹 $\bar H,\bar H^*$。这里既没有把 $Q$ 和 $U$ 同时对角化，也没有在任意自由积分变量上作算子序比较。对花括号用 L08q (2)–(3) 的奇异值积分，得
$$
 \sum_{x,y}y\sum_j\pi_j
   \big\{H_{j,e}[v_j]+(1+z_j)\mathcal R_{Y_{j,e}}\big\},
 \qquad
 \xi_j=(N_j)_{xy},\quad \psi_j=(\mathcal P_Q N_j\,Y_Q)_{xy}.
$$
此处也是精确等式，因未夹乘的迹恰为该积分的左右权常项。故 $\xi_*=\bar N_{xy}$、$\psi_*=(\bar H Y_Q)_{xy}$。

对每个 $x$，令
$$
 J=(Q/(ax))^t,\quad V_{\rm aux}=U^t/(ax)^t,\quad c'=(1-\sigma)/\sigma .
$$
由 [L08p-b](L08pb-signed-stability.md) (4) 的第一、四式与 [L08p](L08p-moving-tangent.md) (6)，无须该稿的标量假设，就有
$$
 p_0Y_Q(\mathcal A_x^{\rm op})^{-1}Y_Q
  =Zx\big[R(J)-I-D(J)(R(J)+c' V_{\rm aux}^\theta)^{-1}D(J)\big].
$$
在带正号的逆项中，令 $\psi_x=(\bar H Y_Q)_x$，取两次行向量试探，权重依次是 $1-e,e$：
$$
       v_1=d\,x^{K/2}\bar H_x,\qquad v_2=d\,\psi_x .
$$
也就是用 $2\operatorname{Re}\bar N_xD(J)v_i^*
          -v_i(R(J)+c'V_{\rm aux}^\theta)v_i^*$
下估该正逆项。仅在第一次用
$U/x\preceq\eta I+\theta U^t/x^t$；第二次保留原样。由于
$c'd^2/a=z\rho=E/Z$，所有 $x$ 相加后涉及 $U^t,Y_QUY_Q$ 的负项恰好抵消 (14) 夹乘后的末项。此步的 $V_{\rm aux}$ 不须与 $J$ 交换。对剩余项才改用 $Q$ 的谱基，$v_1$ 对应 $dX^{K/2}\psi_*$，$v_2$ 对应 $d\psi_*$，故得
$$
 \mathcal E\ge
 \mathcal J_e+\mathcal C+
 p_0\sum_{x,y} y\left\{\mathcal B_e+
               \sum_j\pi_j(1+z_j)\mathcal R_{Y_{j,e}}\right\}.
 \tag{15}
$$
这正是 (3) 的来源。投影中心随 $y$ 变动，却只在**具体奇异值迹**上花一次收缩预算；若先把积分变量放松，再把每个 $y$ 的单位投影向量当成同一向量作 Loewner 比较，L08q §1 所列反例立即阻断。

由 (11)–(15)，恢复 L13f (10)，且该处 $Q_1=Q$。从而其 §4 的锚列酉规范、原 $C'_x$ 配方及 §5 的负试探配对给出同一 $\mathcal E$ 控制的 (11)–(14)（指 L13f 的式号），这里只用 $\mathcal C,\mathcal J_e$，无须补换右权。由于这些最终量已不含奇异值投影，可先逼近奇异 $N_j$，再逼近半正定 $P,Q$，按连续性及酉群紧性取极限。此前取 $n\sigma$，回到 $v_{\rm act}\ge n\sigma-O(k^2)$ 的损失由上述负试探配对吸收。配掉的正负部分沿用 L13b (2)，真实主槽和迹余差的相对损失按 L13f §5 分别为 $O(k^{1/t})$ 和 $O(k^2)$（$t<4$）、零（$t=4$）或 $O(k^{2/t})$（$t>4$）。取真实 $k$ 足够小即可。故凡 (1)、(4) 有统一常数的表族，均得到 $\|T\|_p\ge\|C_{\rm orig}\|_p$，不依赖块维数、列数或最小非零奇异值。

**未决点。** $Z$ 处 (6) 给出全区间的严格中心证书；不能由 $\sum\pi_j/z_j\le(1+O(k^2))/Z$ 直接代入 (6)。分散情形真正要做的是在 (1) 的两个质量约束下同时验证 (4)，可直接取 (5) 作较松的逆向靶并保留余量。即便完成这一步，结论仍限于正紧行比的近正交区。
