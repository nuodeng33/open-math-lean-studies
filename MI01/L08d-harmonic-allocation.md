# L08d：三次差商的任意列调和分摊

这是 [L08e](L08e-near-orthogonal-all-columns.md) 所需的纯标量引理。它把近正交两行的斜率预算化为同一对谱变量上的估计；不限制列数，不用斜率逐个近似常数。这里的幂 $3$ 对应 Schatten 指数 $q=8/3$。经典证明，未 Lean，不主张首创。

## 1. 分摊引理

记 $g(t)=1+t+t^2$，固定 $0<\delta\le1$，$A\in[\delta,1/\delta]$。取有限指标集分成两组 $E,G$，允许一组为空。各点有质量 $\rho_j>0$ 和参数 $z_j>0$，满足
$$
 \sum_j\rho_j=1,\qquad
 \sum_{E}\rho_j/z_j\le \frac{1+\epsilon}{A g(A)},\qquad
 \sum_G\rho_j/z_j\le \frac{1+\epsilon}{A^{-1}g(A^{-1})}.\tag{1}
$$
存在仅依赖 $\delta$ 的 $\epsilon_*,c_*>0$，使 $0\le\epsilon\le\epsilon_*$ 时，可选实数 $r_j$，定义
$$
 \theta_j=\frac{z_j-r_j}{1+z_j},\qquad
 d_j(x,y)=(1+z_j)(\theta_j x^4+(1-\theta_j)y^4)^{1/4}-z_j x.
$$
它们满足
$$
\begin{aligned}
 &0\le r_j\lesssim \min(z_j,1),\qquad z_j-r_j\gtrsim z_j,\\
 &d_j(x,y)\gtrsim y+\min(z_j^{1/4},1)x,\\
 &\sum_E\rho_j\,\frac{y^3}{d_j(x,y)}
       +\sum_G\rho_j\,\frac{x^3}{d_j(y,x)}
 \ \le\ \frac{A^2 x^2+Axy+y^2}{g(A)}-c_*(x-y)^2,\qquad x,y\ge0 .\tag{2}
\end{aligned}
$$
双零比值取零。隐常数只依赖 $\delta$。此外有
$$
 \sum_E\rho_j r_j+\sum_G\rho_j(2-r_j)=\frac{A(1+2A)}{g(A)},\qquad
 \sum_{j:z_j\gtrsim1}\rho_j\gtrsim1 .\tag{3}
$$
第二式指存在两个统一正数作门槛和质量下界。第一式也可由 (2) 在 $x=y=1$ 的取等及一阶导得到。

## 2. 带平移的标量切线

令 $a\in[0,1]$，$b=(1-a)A>0$，$B=a+b$，$c\ge-1/2$。先在 $c>-1/2$ 取 $p_0=1+2c$，置
$$
 h(t)=c+g(a+t),\qquad f_p(t)=\left(t+\frac{p}{h(t)}\right)^4,\quad t\ge0.
$$
声称存在统一 $\eta>0$，对 $p=p_0/(1-\eta)$，在 $t=b$ 的**关于 $t^4$ 的切线**给出全局上界：
$$
 f_p(t)\le f_p(b)+\frac{f_p'(b)}{4b^3}(t^4-b^4),\tag{4}
$$
在 $t\ne b$ 严格，且在 $b$ 处关于 $t^4$ 的二阶导数严格负、切线斜率严格大于一。

先看 $p=p_0$。以 $x=a+t$、$h=c+g(x)$，对 $t^4$ 求二阶导数，其符号为下式的**相反数**（正因子中含 $p$）：
$$
 \mathcal P=3(h^2-pg')(h+t g')-t(th+p)(2(g')^2-hg'').\tag{5}
$$
确实置 $u=t+p/h$，则符号取决于 $t u u''+3u'(t u'-u)$，乘以 $h^4/p$ 即为 $-\mathcal P$。在 $p=p_0$，有
$$
 h^2-p_0g'=[c-(x-x^2)]^2+2x^2(1+2x).
$$
若 $2(g')^2-hg''\le0$，则 $x>0$ 时 (5) 为正。若该括号为正，固定 $x,c$，$\mathcal P/(h+t g')$ 在 $t\ge0$ 递减，故只须验 $t=x$。此时展开为
$$
\begin{aligned}
 3c^3+(17x^2+4x+3)c^2+(17x^4-16x^3-7x^2-4x)c\\
 {}+3x^6+12x^5+30x^4+12x^3+3x^2 .
\end{aligned}
$$
当 $c\ge0$，分别配组 $3c^2+3x^2-4cx$、$4c^2x+12x^3-7cx^2$、
$17c^2x^2+30x^4-16cx^3$，均为非负且 $x>0$ 时严格正。当 $-1/2\le c<0$，用 $3c^3+3c^2>0$ 和 $30x^4+17cx^4\ge0$。故 $p=p_0$ 时 (5) 在 $x>0$ 严格为正，且 $x=0$ 除 $c=0$ 外也为正。

下面说明统一提高 $p$ 的合法性。对 $p=p_0/(1-\eta)$、$0\le\eta\le1/2$，当 $x+|c|\to\infty$，以 $R=1+x^2+|c|$，
$$
 \mathcal P=3c^3+17c^2x^2+17cx^4+3x^6+O(R^{5/2}).
$$
因为 $t=x+O(1)$ 且 $p=O(R)$，所有含 $p$ 的项次数至多 $R^{5/2}$。主项对充分大的 $R$ 有正的统一 $R^3$ 下界（$c<0$ 时有界）。因此任取足够小的固定 $\xi>0$，在 $x\ge\xi$ 或 $|c|\ge\xi$ 时，由紧性可统一取 $\eta>0$ 保持 (5) 严格正。选 $\xi<\min(1/4,\delta/4)$。若 $a<\xi, |c|<\xi$，则 $b\ge(1-\xi)\delta>2\xi$。在 $t\ge\xi$ 仍严格凹，故 (4) 对这些 $t$ 成立；对 $0\le t\le\xi$，在 $\eta=0$ 时因严格凹及连续延拓有严格切线差，参数落在 $0\le a\le\xi, |c|\le\xi$ 的紧集且与切点分离，故缩小 $\eta$ 后仍有严格差。其余情况全段严格凹。由于 $f_p'(t)/(4t^3)\to1$，从切点至无穷的严格凹性还给斜率严格大于一。断言得证。可同时要求 $0<\eta<1/4$。

令 $H_c(w)=h(bw)/h(b)$，$z=b(g(B)+c)/p$，$r=b g'(B)/(g(B)+c)$。换元 $t=bw$，将 (4) 乘以 $(h(b)/p)^4$ 得
$$
 \left(zw+\frac1{H_c(w)}\right)^4
 \ \le\ (1+z)^3\big[(z-r)w^4+1+r\big].\tag{6}
$$
右侧 $w^4$ 系数严格大于 $z^4$，即
$$
                r< z\,[1-(z/(1+z))^3].\tag{7}
$$
于是 $1/d(w,1)\le H_c(w)$，$d$ 如 (2) 用此 $z,r$ 定义。保持 $r$ 不变，任意增大 $z$ 仍成立：$d(x,y)$ 关于 $z$ 递增，因其导数为 $3\Phi/4+x^4/(4\Phi^3)-x\ge0$，其中 $\Phi=(\theta x^4+(1-\theta)y^4)^{1/4}$。特别 (7) 保持（也可直接微分 (7) 右边）。

## 3. 以质量分割，再以逆斜率配给

令 $\mu=\sum_E\rho_j$。唯一选取 $s\in[0,1]$ 使
$$
 \mu=\frac{s g(1-s+s A)}{g(A)}.
$$
这来自 $g(t)=3\int_0^1(1-v+vt)^2\,dv$ 将积分切在 $s$。由此对 $w>0$ 有
$$
 \frac{g(Aw)}{g(A)}
     =\mu D_E(w)+(1-\mu)w^2D_G(1/w),\tag{8}
$$
其中 $D_E(w)=g(a+bw)/g(B)$ 用 $a=1-s,\ b=sA,\ B=a+b$，$D_G$ 以 $1-s,A^{-1}$ 分别代 $s,A$。空组忽略，非空组都满足 §2 的条件。

只述 $E$ 组；$G$ 使用倒数替换。记 $g_0=g(B),\ z_*=b g_0=\mu A g(A)$，故 (1) 给
$\sum_E(\rho_j/\mu)z_*/z_j\le1+\epsilon$。定义
$$
 \lambda'_j=\max\left(0,\frac{2g_0-(1-\eta)z_*/z_j}{2g_0-1}\right),\quad
 M=\sum_E(\rho_j/\mu)\lambda'_j,\qquad \lambda_j=\lambda'_j/M .
$$
取 $\epsilon_*\le\eta/2$，则 $M\ge 1+\eta/[2(2g_0-1)]\ge1+c_1$，其中 $c_1>0$ 一致；另有 $\lambda_j'\le 2g_0/(2g_0-1)\le2$。取
$$
 r_j=\lambda_j b g'(B)/g_0,\qquad
 H_j(w)=1+\lambda_j (D_E(w)-1).
$$
当 $\lambda_j>0$，置 $c=g_0(1-\lambda_j)/\lambda_j$。则 $H_j=H_c$，且
$$
 c\ge-1/2+c_1/2,\qquad
 z_j\ge (1-\eta)\frac{b(g_0+c)}{1+2c}.
$$
第二式由 $\lambda_j\le\lambda'_j$ 移项即得。因此 (6) 及随后的单调性给 $1/d_j(w,1)\le H_j(w)$。当 $\lambda_j=0$，$r_j=0$，由四次均值不小于算术均值得 $d_j(w,1)\ge1$，同一结论仍成立。以 $\rho_j/\mu$ 平均，因 $\lambda$ 均值为一，右侧正好 $D_E(w)$。另一组同理，代回 (8) 已得 (2) 主式的非严格版本。

仍须给出统一的下界。第一，将同一计算用于 $\lambda'_j$（其对应的 $c$ 仍严格大于 $-1/2$），由 (7) 得
$$
 0\le r_j\le (1+c_1)^{-1}z_j[1-(z_j/(1+z_j))^3].
$$
特别 $z_j-r_j\gtrsim z_j$。在 $y=0$ 处于是
$$
 d_j(x,0)\ge
  \left([z_j^4+c_2 z_j((1+z_j)^3-z_j^3)]^{1/4}-z_j\right)x
 \gtrsim \min(z_j^{1/4},1)x
$$
其中 $c_2=c_1/(1+c_1)$；最后看两端极限和紧性。$d_j(x,y)\ge d_j(x,0)$，同时由算术均值 $d_j(x,y)\ge(1+r_j)y-r_j x$。由 $r_j\lesssim\min(z_j,1)$ 合并，得 (2) 的分母下界。

第二，取质量至少 $1/2$ 的组。若为 $E$，则 $b\gtrsim1$，又 $\lambda_j$ 组内均值一、上界二，故 $\lambda_j\ge1/2$ 的总质量至少 $1/6$。在这些点上 $z_j\gtrsim1$，且 $c$ 同时有统一上界和 $-1/2+c_1/2$ 下界。取 (6) 的初始 $z=(1-\eta)b(g_0+c)/(1+2c)$，它与 $b,c$ 一起落在紧集，$z>0$ 离零。由 (4) 在切点的严格二阶和其余点的严格切线差，连续性给出
$$
 H_j(w)-1/d_j(w,1)\gtrsim(w-1)^2,\qquad 0\le w<\infty .
$$
这里先取初始分母，后用 $z_j\ge z$ 的单调性；在无穷端用 $H_j$ 的正二次首项及 (7) 使初始分母线性增长。若大组为 $G$，用 $w^2(1/w-1)^2=(w-1)^2$。平均后乘 $y^2$，在 $w=x/y$ 代入，零轴由连续性补齐。这证明 (2)，也给出 (3) 的质量下界。

## 4. 后续要用的余量比较

逐点略下标，令
$$
 J=(1+z)\left[(\theta x^4+(1-\theta)y^4)^{1/4}-\theta x-(1-\theta)y\right]
   =d+r x-(1+r)y.
$$
对 $x+y>0$，
$$
 0\le J\lesssim d,\qquad
 J\frac{y^3}{d^2}+y^2\left(1-\frac{y}{d}\right)^2\lesssim(x-y)^2.\tag{9}
$$
第一式来自算术均值和 (2) 分母下界。若 $x/y$ 在 $[1/2,2]$ 外，第二式由 $d\gtrsim y$ 和第一式即得。否则对 $d$ 关于 $x$ 求导，在 $x=y$ 处值及导数分别是 $y,-r$；二阶导数为
$3(1+z)\theta(1-\theta)x^2y^4/(\theta x^4+(1-\theta)y^4)^{7/4}\lesssim 1/y$，
因为 $(1+z)(1-\theta)=1+r$ 一致有界。Taylor 得 (9)。双零时按加权项全零理解。

