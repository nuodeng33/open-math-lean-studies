# L08h：所有 $K\ge2$ 的标量分摊，免逐参数多项式证书

**用途和边界。** 本文给 [L08f](L08f-continuous-allocation.md) 的标量输入一个不同的证明，推广到任意固定实数 $K\ge2$。分摊变量 $r_j$ 允许略为负，但 $1+r_j$ 有统一正下界，$z_j-r_j$ 仍控制 $z_j$；这些正是 [L08g](L08g-resolvent-orthogonal.md) §2 配方所用的系数。**这不是对所有 $q=2+2/K$ 的矩阵近正交定理**：$K>3$ 还须另证对偶非整数迹余差。此稿只作经典证明；不用有限多项式检查、数值求根或随机模拟，未 Lean，未主张首创。

## 1. 命题

固定 $0<\delta\le1$、$A\in[\delta,1/\delta]$ 和 $K\ge2$。令 $t=K+1$，
$$
 G_\alpha(x)=\frac{1-x^\alpha}{1-x},\qquad g=G_K
$$
（取连续延拓）。两组有限列 $E,G$ 具有质量 $\rho_j>0$、参数 $z_j>0$，满足
$$
 \sum_j\rho_j=1,\quad
 \sum_E\rho_j/z_j\le(1+\epsilon)/(A g(A)),\qquad
 \sum_G\rho_j/z_j\le(1+\epsilon)/(A^{-1}g(A^{-1})).
$$
常数可只依赖 $\delta,K$。对充分小的 $\epsilon\ge0$，能选 $r_j$，使得
$$
 \begin{aligned}
 &1+r_j\gtrsim1,\qquad r_j\lesssim \min(z_j,1)\ \text{（单侧）},\qquad z_j-r_j\gtrsim z_j,\\
 &\theta_j=(z_j-r_j)/(1+z_j),\quad
 \Phi_j(x,y)=(\theta_j x^t+(1-\theta_j)y^t)^{1/t},\qquad
 d_j(x,y)=(1+z_j)\Phi_j(x,y)-z_j x,\\
 &d_j(x,y)\gtrsim y+\min(z_j^{1/t},1)x .
 \end{aligned}\tag{1}
$$
对任意 $x,y\ge0$，
$$
 \begin{aligned}
 &\sum_E \rho_j \frac{y^K}{d_j(x,y)}
        +\sum_G\rho_j\frac{x^K}{d_j(y,x)}
 \le \frac{y^{K-1}g(Ax/y)}{g(A)}
                  -c_*(x-y)^2(x+y)^{K-3},\\
 &\sum_E \rho_j r_j+\sum_G \rho_j(K-1-r_j)=A g'(A)/g(A).
 \end{aligned}\tag{2}
$$
$c_*>0$，轴上归一化按连续值，双零项均置零。另记 $J_j=d_j+r_jx-(1+r_j)y$，则
$$
 0\le J_j\lesssim d_j,\qquad
 J_j y^K/d_j^2+y^{K-1}(1-y/d_j)^2\lesssim(x-y)^2(x+y)^{K-3}.\tag{3}
$$
总质量有正下界的一批列满足 $z_j\gtrsim1$，直接由两条谐上界得到。

## 2. 谐变量中的分裂方向

先看单组。用 $v=1/z>0$ 记谐变量，固定 $w>0$。置
$$
 \begin{aligned}
 d(w,1)&=(1+z)(\theta w^t+1-\theta)^{1/t}-z w,\qquad
 \theta=(z-r)/(1+z),\quad F(v,r;w)=1/d(w,1),\\
 r_D(v)&=z-\frac{(z+D)^t}{(1+z)^K},\qquad 0\le D<1 .
 \end{aligned}
$$
曲线 $r=r_D(v)$ 恰好保持 $d(1,0)=D$。设
$s=(z+D)/(1+z)=(1+Dv)/(1+v)$，则
$$
 \theta=s^t,\qquad 1+r_D=(1-D)G_t(s).
$$
$G_t(s)=t\int_0^1(1-u+us)^{t-1}\,du$ 递增且凸，故 $r_D$ 关于 $v$ 递减且凸，并且
$$
        0\le-\frac{r_D'(v)}{1+r_D(v)}\le\frac{tK/2}{(1+v)^2}.\tag{4}
$$
对给定 $v$，$r_D$ 随 $D$ 从 $r_0(v)$ 严格降至 $-1$。

**方向引理。** 每个 $w>0$，在每个 $r=r_D(v)$ 上，$F$ 关于 $(v,r)$ 的 Hessian 在向量 $(1,r_D'(v))$ 上非正。这里取的是切线方向的二次型，不是沿曲线的二阶导数。

证明。写 $u=(\theta w^t+1-\theta)^{1/t}$、$a=w/u$、$b=s a\in(0,1)$。关于 $(z,r)$ 沿切线斜率 $\alpha=1-s^t-t(1-s)s^{t-1}$ 求一、二阶方向导数（固定此斜率），记作 $\dot d,\ddot d$；另以 $d_z$ 表示固定 $r$ 的偏导。直接微分得
$$
 \begin{aligned}
 d_z/u &= 1-a+(a^t-1)/t,\qquad B=s^{t-1}(a^t-1)/G_t(s),\\
 \dot d/u&=1-a+B,\qquad
 \ddot d/u=-K B^2/(1+z).
 \end{aligned}
$$
例如 $\partial_\theta u/u=(a^t-1)/(t(1-\theta))$，而 $1-\theta-\alpha=t(1-s)s^{t-1}$。变回 $v$，待证二次型为
$z^4(2\dot d^2/d^3-\ddot d/d^2)-2z^3 d_z/d^2$。等价于
$$
 \frac{\lambda(1-a+B)^2}{1-\lambda a}
                +\tfrac K2\lambda B^2\le 1-a+(a^t-1)/t,
                \qquad\lambda=z/(1+z)\le s .
$$
左侧随 $\lambda$ 增，故以 $s$ 代替之并同乘 $s$ 即可。用 $s B=(b^t-s^t)/G_t(s)$，所需式变为
$$
 (1-b)\left(1-\frac{G_t(b)}{G_t(s)}\right)^2
        +\frac K2\left(\frac{b^t-s^t}{G_t(s)}\right)^2
 \ \le\ s-b+\frac{b^t-s^t}{t s^{t-1}} .\tag{5}
$$

**一个 Stieltjes 余差。** 置 $S=s^t,\ Y=b^t,\ f(X)=X^{1/t}$，
$h(X)=(1-X^{1/t})/(1-X)$。有
$$
 h(X)=\int_0^\infty\frac{d\mu(\ell)}{X+\ell},\qquad
 d\mu(\ell)=c_t\,\ell^{1/t}\frac{d\ell}{1+\ell},\quad
 c_t^{-1}=\int_0^\infty\frac{\ell^{1/t-1}}{1+\ell}\,d\ell .
$$
只需将 $f(X)=c_t\int X\ell^{1/t-1}/(X+\ell)\,d\ell$ 在 $1,X$ 取差商。由同一积分，
$$
 f(S)-f(Y)+f'(S)(Y-S)=(Y-S)^2
              \int\frac{1+\ell}{(S+\ell)^2(Y+\ell)}\,d\mu(\ell).
$$
将 $1+\ell=(1-Y)+(Y+\ell)$ 拆开；第一项用 Cauchy–Schwarz，第二项直接积分，得下界
$$
 (1-Y)\frac{(h(Y)-h(S))^2}{h(Y)}-(Y-S)^2 h'(S).
$$
又 $2(h')^2\le h h''$ 由同一积分的 Cauchy–Schwarz 给出，故 $1/h$ 凹，在 $S\le1$ 有 $(1/h)'(S)\ge (1/h)'(1)=K/2$。由此得到 (5)，方向引理得证。

## 3. 从一个切点分到任意给定列

**分摊引理。** 设 $v_0>0,\ -1<R\le r_{D_0}(v_0)$，其中 $0<D_0<1$。给定任意有限正质量概率分布 $\pi_j$ 及 $v_j>0$ 满足 $\sum\pi_j v_j\le v_0$。则可取 $r_j$，使
$$
 \begin{aligned}
 &\sum\pi_j r_j=R,\qquad
 -1+e^{-tK}(1+R)\le r_j\le r_{D_0}(v_j),\\
 &\sum\pi_j F(v_j,r_j;w)\le F(v_0,R;w)\qquad\text{同时对所有 }w>0.
 \end{aligned}\tag{6}
$$

先设均值相等。考察要拆成两点 $0<l<v_0<u$ 的情形。在 $[l,u]$ 上作步长 $h=(u-l)/n$ 的网格。取逼近 $v_0$ 的内部网格点作初值，$r$ 初值取同一条曲线 $r_D$ 上的对应值（$R=r_D(v_0)$）。每一步在当前状态 $(v,r)$，由 $r=r_D(v)$ 重新取 $D$，以相等权重取
$$
                  (v\pm h,r\pm h\,r_D'(v))
$$
（同号），首坐标到达端点就停止。由凸性有新 $r\le r_D(v\pm h)\le r_{D_0}(v\pm h)$；由 (4) 取小 $h$ 后新 $r>-1$。故始终可行。停止步数期望至多 $(u-l)^2/h^2$：在停止前每步 $(v-l)(u-v)$ 的平均减少恰为 $h^2$，先截在任意有限步求和再取极限即可。两坐标的终止均值分别是初值，因为每步均值不变且全程有界。

固定任意 $w>0$。$F$ 在 $l\le v\le u,-1\le r\le r_{D_0}(v)$ 及其一个邻域三阶光滑：$\theta>0$ 且 $d(w,1)\ge D_0 w$，即使 $r=-1$ 也可用。方向引理及 Taylor 展开表明一次分裂的 $F$ 均值至多增加 $O_w(h^3)$，常数此处还可依赖 $l,u,D_0$。总计至多增加 $O_w(h)$。在每个出口以该出口的条件均值代替终止 $r$，由 $d$ 关于 $r$ 凹、$F$ 关于 $r$ 凸，$F$ 均值不会增加。令 $h\downarrow0$，取两个出口均值收敛的共同子列；出口概率由首坐标均值决定，恰趋给定两点权重。此子列的选择只看两个 $r$ 值，不看 $w$，故所得不等式对每个 $w>0$ 同时成立。

还要保证多次拆分不使 $1+r$ 趋零。在下出口 $l$ 的条件均值满足 $1+r_l\ge1+R$，因为 $(u-v)(1+r)$ 每步平均增加 $-h^2r_D'(v)\ge0$。在上出口取
$$
 G_l(v)=\int_l^v\exp\left(\int_l^x \frac{tK}{(1+y)^2}\,dy\right)dx .
$$
则 $1\le G_l'\le e^{tK}$，$(1+r)G_l''+2r_D' G_l'\ge0$ 由 (4) 成立。故 $G_l(v)(1+r)$ 每步平均至多减少 $O(h^3)$，按上述极限得
$$
 \frac{v_0-l}{u-l}\,G_l(u)(1+r_u)\ge G_l(v_0)(1+R).
$$
这给 $1+r_u\ge e^{-tK}(1+R)$。一般有限分布先合并重合点，每次把最大点作为上出口，其余点的加权平均作为下出口。下出口再继续分裂；它的 $1+r$ 不降，而上出口不再分裂，故只损失一次因子 $e^{-tK}$。所有步骤都维持同一个 $D_0$，并保持 (6) 所需方向。

若初始均值不足，先将全部 $v_j$ 同加非负常数补足均值，完成后再改回原值，保持 $r_j$ 不变。$r_{D_0}$ 递减维持上界；固定 $r$ 增大 $z$ 使 $d$ 不减，因为 $d_z/u=1-a+(a^t-1)/t\ge0$。故 (6) 仍成立。

## 4. 单组标量切线

任取 $0\le a<1,\ b>0$，置
$$
 B=a+b,\qquad Z=b g(B),\qquad R=b g'(B)/g(B),\qquad D_a(w)=g(a+bw)/g(B).
$$
有
$$
 \begin{aligned}
 &0<R<Z-Z^t/(1+Z)^K,\qquad
 F(1/Z,R;w)\le D_a(w).
 \end{aligned}\tag{7}
$$
在 $w=1$ 相切且二阶差严格正，其余 $0\le w<\infty$ 严格；$w\to\infty$ 时 $D_a$ 的 $w^{K-1}$ 首项严格正而 $F=O(1/w)$。

为证明，写
$$
 H(x)=x+1/g(x)=\frac{x^t-1}{x^{t-1}-1},\quad
 H(x)^t=\left[\frac Kt\int_0^1(1-\lambda+\lambda x^t)^{-1/t}\,d\lambda\right]^{-t}.
$$
这是关于 $x^t$ 的严格凹函数，内点二阶导严格负。确实对 $X=x^t$、$f_\lambda=1-\lambda+\lambda X$，按密度正比于 $f_\lambda^{-1/t}$ 加权取期望，右侧作为函数的二阶导除以自身等于 $-(1+1/t)\operatorname{Var}(\lambda/f_\lambda)<0$。同式也给 $H'(x)>0$，而由 $g'(x)>0$ 有 $H'(x)<1$。

从而 $(H(a+u)-a)^t$ 关于 $u^t$ 仍有严格负二阶导：在 $x=a+u$ 只需
$$
 \frac{H''(x)}{H'(x)}
 < K\left(\frac1{x-a}-\frac{H'(x)}{H(x)-a}\right).
$$
$a=0$ 时刚证，右边在固定 $x$ 时随 $a$ 增，因为 $H(x)>x,\ H'(x)<1$。在 $u=b$ 作切线，令 $u=bw$，乘 $g(B)^t$ 得
$$
 (Z w+1/D_a(w))^t
        \le (1+Z)^K\big[(Z-R)w^t+1+R\big].
$$
切线斜率严格大于极限斜率，故 $(1+Z)^K(Z-R)>Z^t$。这就给 (7) 及全部严格性，包括左端由连续性和内点严格凹得到的严格切线差。

若 $(a,b)$ 在 $[0,1)\times(0,\infty)$ 的紧子集，(7) 可统一取 $D_0>0$ 使 $R\le r_{D_0}(1/Z)$，并可在 $1/Z$ 换成 $(1+\epsilon)/Z$ 后仍有
$$
 D_a(w)-F((1+\epsilon)/Z,R;w)
                    \gtrsim (w-1)^2(w+1)^{K-3} .\tag{8}
$$
事实上 $F(v,r;1)=1,\ \partial_w F(v,r;1)=r$ 与 $v$ 无关，所以只需用切点的正二阶差，归一化区间其余部分（含无穷端）用严格差和紧性。$D_0$ 同样可略减而保持可用。

## 5. 合并两组

写 $\mu=\sum_E\rho_j$，唯一取 $\sigma\in[0,1]$ 使
$\mu=\sigma g(1-\sigma+\sigma A)/g(A)$。用 $g(x)=K\int_0^1(1-v+v x)^{K-1}dv$ 在 $\sigma$ 处分段即有
$$
 \frac{g(Aw)}{g(A)}
       =\mu D_E(w)+(1-\mu)w^{K-1}D_G(1/w).
$$
其中 $D_E$ 用 §4 的 $a=1-\sigma,\ b=\sigma A$，$D_G$ 用 $a=\sigma,\ b=(1-\sigma)/A$。空组不计。两组对应的 $Z$ 为
$$
 Z_E=\mu A g(A),\qquad Z_G=(1-\mu) A^{-1} g(A^{-1}).
$$
若 $\mu$ 远离 $0,1$，两对参数均在所需紧集。按组归一化其质量，谐上界正是 $\sum\pi_j v_j\le(1+\epsilon)/Z$。各组用 (6)、(8)，后一组再作 $w\mapsto 1/w$ 并乘 $w^{K-1}$，严格余项不变。相加并恢复齐次即得 (2)，其质量恒等式由在 $w=1$ 求导或由 (6) 的均值给出。

为保证常数与组质量无关，若 $0\le\mu\le\mu_0$ 充分小，整个 $E$ 组取 $r_j=0$，此时 $d_j(w,1)\ge1$ 由幂平均可知。$G$ 组保留上述 $Z_G$，但令
$$
 R_G=K-1-\frac{A g'(A)}{(1-\mu)g(A)} .
$$
当 $\mu=0$，这就是 $a=0,b=1/A$ 的 (7) 参数（用 $g(A)=A^{K-1}g(1/A)$）。故对小 $\mu,\epsilon$ 仍有 $R_G\le r_{D_0}((1+\epsilon)/Z_G)$，且
$$
 \frac{g(Aw)}{g(A)}-\mu-(1-\mu) w^{K-1}
                    F((1+\epsilon)/Z_G,R_G;1/w)
                   \gtrsim(w-1)^2(w+1)^{K-3}.
$$
这沿用 (8) 相同的紧性：$w=1$ 的常数和导数由 $R_G$ 的选取精确消去，归一到 $w/(1+w)\in[0,1]$ 时两端连续，$\mu=\epsilon=0$ 已有严格余量。再对 $G$ 组应用 (6) 即可。$1-\mu$ 很小时交换两组及 $A,1/A$ 即得。取上述固定的小 $\mu_0>0$ 后，其余质量均落在先前紧集。

最后核对 (1)、(3)。凡用 (6) 的组都有 $1+r_j\gtrsim1,\ r_j\le r_{D_0}(v_j)\le\min(z_j,K)$，且
$$
 z_j-r_j\ge\frac{(z_j+D_0)^t}{(1+z_j)^K}\gtrsim z_j,\qquad
 d_j(x,y)\ge D_0 x,\quad d_j(x,y)\ge(1+r_j)y-r_j x.
$$
两下界合并给 $d_j\gtrsim x+y$。取 $r_j=0$ 的组有 $d_j\ge y$，且
$d_j(1,0)=[z_j(1+z_j)^K]^{1/t}-z_j\gtrsim\min(z_j^{1/t},1)$，由两端极限即可。于是 $0\le J_j\lesssim d_j$。在 $x\asymp y>0$ 时
$$
 \partial_x^2 d_j=K(1+z_j)\theta_j(1-\theta_j)x^{t-2}y^t/\Phi_j^{2t-1}
 \lesssim1/y
$$
因为 $(1+z_j)(1-\theta_j)=1+r_j\le 1+K$。在 $x=y$ 有 $d_j=y,\ \partial_x d_j=-r_j$，故得 (3)；其余区域由 $d_j\gtrsim y$ 直接给出。证毕。

**与矩阵证明的接口。** L08g 式 (6) 中出现的是 $(z_j-r_j)K_X+(1+r_j)K_Y$，两系数的下界由 (1) 保证；锚列的存在、谱差的强余项和相位恢复所需的量均由 (1)–(3) 给出。故在原先的 $2\le K\le3$ 区间可以用本文取代 L08f。更大 $K$ 的纯矩阵余差尚须另行处理。

