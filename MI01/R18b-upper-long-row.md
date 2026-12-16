# R18b：连续上侧 $12/5\le p\le8/3$ 排除三射线严格最坏点

**定理。** 对 $4\le q\le6,\ p=2q/(q-1)$，在 [G04](G04-global-extremal-pencils.md) 的任意固定有限输出上限、允许任意有限列数和相容列宽的原上界问题中，严格全局最坏点的标量列外积不能张成 $\mathrm{Sym}_2(\mathbb R)$。实、复均可。仍须排除两射线；不从此推导下侧结论。本篇是经典证明加连续区间的舍入误差外包 [check_r18b.cpp](check_r18b.cpp)，未 Lean。

## 1. 两种指数比例与同一个长行伸缩

反设三射线存在。按 [R18](R18-continuous-mixed-moments.md) §1、[R18a](R18a-small-weight-cap.md) 及其引用的上侧半幂比较，$H$ 谱归一为 $1,r$，短行顶谱权为 $w$，满足 R18a (1) 及其前提 $\tau>R$。按该表选 $n=6$ 或 $8$，**本篇重新定义 $s,t$**：
$$
 \begin{gathered}
 K=q-1,\quad d=q/2,\quad s=n/q,\quad k=n-s,\quad e=s-1,\quad
 m=n/2,\quad A=m-1,\quad a=A/s,\quad b=(A+2)/s,\quad t=r^{1/s}.\\
 n=6:\quad 1\le s\le9/8,\quad t<1/2;\qquad
 n=8:\quad 3/2\le s\le2,\quad t<2^{-3/4}.
 \end{gathered}
$$
用 $W=(TT^*/\gamma)^{1/K}$ 表示原上界的算子参考量，与 $H$ 同比归一，$P$ 是**长行**投影，$D_i=1-w+wr^i$。沿用 $\Delta_i=\mathcal W_i(W)-\mathcal W_i(H)$，换行不变。由 [L19 §3](L19-two-channel-support.md) 和 R18a 中 $a_n=a$ 的许可，及上侧半幂比较，
$$
                 \Delta_a<0,\qquad \Delta_d\ge0 .
$$

令
$$
 B=6/5,\quad \rho=\frac{k-A}{k-s},\quad l=B^{1/k}t^\rho,\quad
 v=t/l,\quad T_0=t^k,\quad L=l^k=B r^{H_n}.
$$
有 $t<l<1$，因 $7/10\le\rho<1,\ k\ge39/8$。唯一取 $0<c<1$ 使
$$
 w=\frac{(1-c^k)(L-T_0)}{(1-T_0)(1-Lc^k)},\qquad j=ct,\qquad J=j^k.    \tag{1}
$$
右侧连续严格递减，且由 R18a 得 $1-c^k<\delta_n$。特别 $-\log c\le1/3$（$n=6$）或 $\le1/7$（$n=8$），包括 $w$ 任意小时的闭盒外包。

用 [R13 §1](R13-long-row-short-spectrum.md) 的积分恒等式和 [U57 §2](U57-paired-Schur-potentials.md) 的真实长行伸缩，不用 R13 的渐近条件。设 $x=y^s$ 为算子谱变量，取
$$
 \begin{gathered}
 G_i(y)=y^k\frac{y^s-i^s}{y^k-i^k},\qquad
 \omega=\frac{(1-T_0c^k)(1-c^k)}{(1-L)(1-v^k)},\qquad
 F(y)=G_l(y)+\eta G_j(y),\qquad \eta=v^k\omega .
 \end{gathered}                                                      \tag{2}
$$
可去奇点取极限。确实 (1) 等价于 $L+J=1+T_0-D_K+D_KLJ/T_0$。取伸缩 $1+\xi=LJ/T_0=L c^k\in(0,1)$。对有限支撑概率分布 $\nu$ 令
$$
 k_\nu(u)=\int\frac{x^K}{u+x^K}\,d\nu(x),\qquad
 \mathcal V(\nu)=C\int_0^\infty u^{1/K}[\xi k_\nu(u)-\log(1+\xi k_\nu(u))]\,du .
$$
$\nu_*=(1-w)\delta_1+w\delta_r$ 上 $k_* /(1+\xi k_*)=(D_K u+T_0)/[(u+L)(u+J)]$，两极留数之比 $1:(1-J)(T_0-J)/((1-L)(L-T_0))=1:\eta$。因此可取 $C>0$ 使变分为 $F(x^{1/s})$。势关于概率权凸、谱同比伸缩 $q$ 次齐次；在任意长行正交单位基的 $W$ 谱分布 $\nu_i$ 上 $\sum_i\mathcal V(\nu_i)\le\mathcal V(\nu_*)$。后一个方向用真伸缩和迹对数的对角 Jensen，具体见上述两引文；$q/K\in(1,2)$，零谱不需取逆。每个实际参数 $\xi>-1$，积分及参考伸缩导数在零端 $O(u^{1/K})$，无穷端 $O(u^{1/K-2})$，不取一致的 $\xi$ 下限。

## 2. 双切式与收尾

记 $a_0=D_a,\ b_0=D_b,\ h(y)=b_0y^A+a_0 y^{A+2}$。令
$$
 \begin{gathered}
 f_1=F(1),\ p_1=F'(1),\quad f_0=t^{-A} F(t),\ p_0=t^{1-A}F'(t),\\
 I=(1-t)(b_0-ta_0),\quad \delta=a_0-b_0=wt^A(1-t^2),\\
 H_0=(1-t)^2 I
  \begin{cases}2(1+t),&n=6,\\ 3+4t+3t^2,&n=8,\end{cases}\\
 \lambda=\frac{(1-t^m)(tp_1+p_0)-nt(f_1-t^A f_0)}{H_0},\quad
 D=(\lambda h'(1)-p_1)/m,\\
 \beta=\frac{f_1-t^A f_0-p_1(1-t^m)/m+
      \lambda[\delta(1-t^m)/m+t^A I]}{(1-t^m)^2},\qquad \alpha=D-2\beta,\\
 E=\lambda(I-t\delta/m)-f_0+[p_1/m+(2-t^m)\beta]t .
 \end{gathered}                                                      \tag{3}
$$
$H_0>0$ 因 $b_0-ta_0=(1-t)(1-w-wt^{A+1})>0$。对函数 $h$ 取 $\lambda$ 的分子恰得 $H_0$，该分子消去 $1,y^m,y^n$；再用高端导数、两端值之差、低端值，依次得 $D,\beta,E$。因此
$$
       \Pi(y)=F(y)+Et^A+\alpha y^m+\beta y^n-\lambda h(y)
$$
在 $1,t$ 恰满足两个值与两个导数为零。后文证明
$$
             E,\alpha,\beta,\lambda>0,\qquad \Pi(y)\ge0\quad (y\ge0). \tag{4}
$$

先据此结束证明。令 $m_i=\int x^i d\nu$，在概率分布上取
$$
 \mathcal E=\mathcal V+\frac{\alpha}{2D_d} m_d^2+\beta m_q-\lambda m_a m_b .
$$
参考处的变分加常数即 $\Pi(x^{1/s})$，故谱同比伸缩给 $q\mathcal E_*=0$。固定 $m_a=D_a$，余项对概率权凸，变分不等式给 $\mathcal E\ge\int \Pi(x^{1/s})\,d\nu\ge0$；同比伸缩还原至所有分布，全零另取等。在 $P W^a P$ 的行内谱基对各谱分布求和，混合积给精确迹，平方矩项用对角 Jensen，结合 $q$ 次行配平得
$$
      0\le\sum_i\mathcal E(\nu_i)
       \le\lambda\Delta_a-\frac{\alpha}{2D_d}\Delta_d<0,
$$
矛盾。

## 3. 两个尺度的有理下撑

下文常用 $Y=y/t$。精确的低端归一为
$$
 t^{-A}F(tY)=C_*Y^nG_v(1/Y)+\phi G_c(Y),\quad
 C_*=B^{s/k-1},\qquad \phi=B^{-1}t^{s(A-s)/(k-s)}\omega.            \tag{5}
$$
特别 $Y^nG_v(1/Y)=Y^k[1-(vY)^s]/[1-(vY)^k]$。

对任意 $0<i\le1$ 设
$$
 f=\frac{e(1-i)}{1-i^e},\quad C_i=\frac{1-f}{1-i},\quad
 B_i=\frac{f-i^{1-e}}{1-i},\quad
 N_i(y)=i^e(1-C_i)+(e/f+i^eC_i)y,
$$
$$
 Q_i(y)=i^{n-2}B_i+f\sum_{h=1}^{n-2} i^{n-2-h}y^h+C_i y^{n-1},
 \qquad P_i(y)=y^{n-1} N_i(y)/Q_i(y).
$$
极限包括 $e=0$ 时 $f=(1-i)/(-\log i)$ 及 $i=1$ 时 $f=1,\ C_i=B_i=(1-e)/2$。$f$ 是 $x^{e-1}$ 在 $[i,1]$ 的平均的倒数，故 $i^{1-e}\le f\le1$，并有 $0\le B_i,C_i\le1$。各系数非负且 $Q_i(y)>0$ 于 $y>0$。

有 $G_i(y)\ge P_i(y)$ 且在 $1$ 处保值保导。事实上，设 $U(y)=(y^e-i^e)/(y-i)$；$0<e<1$ 时它有核 $1/(z+y)$ 的正积分表示（密度正比于 $z^e/(i+z)$）。由 Cauchy 得 $U U''\ge2(U')^2$，$1/U$ 凹。取 $1$ 处切线给 $U(y)\ge(e/f)/(1-C_i+C_i y)$。而
$$
 G_i(y)= y^{n-1}\frac{i^e+yU(y)}
     {\sum_{h=0}^{n-2} i^{n-2-h}y^h-i^k U(y)}
$$
中分母是 $y^e(y^k-i^k)/(y-i)>0$，故可将 $U$ 换为此下界。化简即得 $P_i$。$e=0,1$ 由极限或直接代入。反向项 $Y^nG_v(1/Y)$ 同理以 $Y^nP_v(1/Y)$ 下撑，等价于把 $N_v,Q_v$ 依次数 $1,n-1$ 分别倒序。

## 4. $2^{-16}\le t$ 的仿射算术证书

[check_r18b.cpp](check_r18b.cpp) 在 [R12](R12-long-row-compact.md) §4 及其 [勘误](R12-erratum.md) 的 IEEE binary64 契约下直接引用同版 [check_r12.cpp](check_r12.cpp)。禁 fast-math、禁 FMA 合并，开启断言、舍入到最近。在该目录运行：

```
g++ -std=c++17 -O3 -frounding-math -ffp-contract=off check_r18b.cpp -o /tmp/check_r18b
/tmp/check_r18b
```

闭盒变量为 $g=-\log_2 t$，$u,z\in[0,1]$。$n=6$ 用 $1\le g\le16,\ e=u/8,\ -\log c=z/3$；$n=8$ 用 $3/4\le g\le16,\ e=(1+u)/2,\ -\log c=z/7$。引入的 $c=1$ 仅作闭包。允许先跳过被 R18a §1 排除的整盒：用该稿变量 $\hat s=6s/n,\ \hat t=t^{n/6}$，重算 $X,R,\gamma_0$，只在
$$
 2\hat t>5X\qquad\text{或}\qquad
 (R+X\hat t^{2-\hat s}/\gamma_0)w>
 (1-w)\hat t^{5-\hat s}(X-R\hat t)
$$
之一严格成立的闭盒跳过；不在跳过的盒上声称双切非负。

其余盒核 (3) 的正性及两段下界：
* $y\ge27l/25$，在 (2) 用 $P_l+\eta P_j$。
* $Y\le27/(25v)$，在 (5) 用 $C_*Y^nP_v(1/Y)+\phi P_c(Y)$。

分别取 $\Pi$ 与 $t^{-A}\Pi(tY)$ 的下撑，通分后分子 $U$ 均有双因子 $(y-1)^2$（低段用 $Y$）。因此商的第 $i$ 项系数恰有两式
$$
 \sum_{j\le i}(i-j+1)U_j,\qquad \sum_{j\ge i+2}(j-i-1)U_j .
$$
脚本小次用前式、大次用后式。因分母各系数非负，分子中唯一的负贡献次数在 $[A,2n+A]$，故 $i<A$ 或 $i>2n+A-2$ 的商系数已知非负，外包不足时保守替为零。高段平移 $27l/25$，低段倒序再平移 $25v/27$，即验非负半轴，次数至多 $3n-4\le20$。用 R12 的系数下界和 Bernstein 二分，所有盒均通过。实际叶数 $6763,20110$（含排除盒 $962,1029$），最大深度均为 $21$。

为避免相减消失，程序对 $z=-\log i$ 用
$$
 B(x)=\sum_{j\ge0}(-x)^j/(j+2)!,\quad H(x)=1-xB(x),\quad
 f=H(z)/H(ez),\quad C_i=\frac{B(z)-eB(ez)}{H(z)H(ez)}.
$$
也用 $B_i=(1-e)H((1-e)z)/H(z)-C_i$；$G_i(1)=sH(sz)/(kH(kz))$，导数等于此值乘 $k+sB(sz)/H(sz)-kB(kz)/H(kz)$。离零时可直接用 $G_i(1)=(1-i^s)/(1-i^k)$、$G_i'(1)=(s-ki^kG_i(1))/(1-i^k)$。所有调用 $B$ 的真实参数在 $[0,3]$，截至 $j=28$，余项至多 $3^{29}/31!<10^{-19}$，额外半径 $10^{-14}$。$f,C_i,B_i$ 与 $[0,1]$ 交时把舍入另加到半径；无法取正分母或超越函数中心范围不足时二分。未调用库的浮点幂、对数或指数。

## 5. $0<t\le2^{-16}$ 的解析尾端

### 5.1 常数

写 $g_i(x)=x^K(x-i^s)/(x^K-i^k)$，则 $G_i(y)=g_i(y^s)$。有
$$
       x-i^s\le g_i(x)\le x,\qquad
       0\le g_i'\le1,\qquad g_i''\ge0.
$$
缩放至 $i=1$，$g_1=x-1+(x-1)/(x^K-1)$。末项的二阶导数是 $Kx^{K-2}/(x^K-1)^3$ 乘
$(K-1)x^{K+1}-(K+1)x^K+(K+1)x-(K-1)$，括号在 $1$ 为零，导数为 $(K+1)[(K-1)x^K-Kx^{K-1}+1]\ge0$。一阶导范围由两端极限。函数界直接代入。

尾端有
$$
 l<1/2048,\quad v<11/100,\quad w<10^{-5},\quad \eta<10^{-4},
 \quad 5/6\le C_*\le9/10 .
$$
这里 $1-\rho=(A-s)/(k-s)\ge1/5$，且 $k\ge39/8$。$n=8$ 更有 $1-\rho\ge1/4$，故 $v\le1/16$。由 (5) 的指数 $s(A-s)/(k-s)$ 在两段分别至少 $1/5,\,9/20$，以及 $\omega\le[(1-L)(1-v^k)]^{-1}$，有
$$
 \phi\le1/10\ (n=6),\qquad \phi\le1/100\ (n=8).
$$
于是
$$
 \begin{aligned}
 1-l^s\le f_1\le1+\eta,\quad &1-6l^k\le p_1/s\le1+\eta,\\
 0\le f_0\le C_* /(1-v^k)+\phi,\quad&
 C_*(k-n v^s)\le p_0\le C_* k/(1-v^k)^2+\phi s .
 \end{aligned}                                                     \tag{6}
$$
低端用 (5) 中第一项的显式导数，$p_1$ 下界也直接用 §4 的 $G_l'(1)$。由 $1-10^{-4}\le H_0/A\le1+10^{-4}$，代入 (3) 得
$$
 8/5\le\lambda\le7/3,\quad 0<\alpha<5,\qquad
 1.01>\beta>
 \begin{cases}.60,&n=6,\\ .49,&n=8,\end{cases}
 \qquad E>\lambda-1.003 .
$$
具体地，$n=6$ 时 $3.51<p_0<4.62$，$n=8$ 用 $v^s\le1/64$ 得 $4.89<p_0<5.88$；$\lambda$ 分子与 $p_0$ 差小于 $.001$。$\beta$ 与 $1-s/m$ 差小于 $.002$，因 $|f_1-1|\le1/2048,\ |p_1/s-1|<.0001,\ 0\le\delta\le t^A$。再用 $2m(1-w)\le h'(1)\le2m$ 及 $f_0<1.001$ 即得。特别 $E>0$。

### 5.2 低端与中段

若 $Y=y/t\le1/2$，仅 $E$ 已超过 $\lambda(b_0+a_0 t^2Y^2)Y^A$。在 $1/2\le Y\le4$，对 $Y^A$ 求 $t^{-A}\Pi(tY)$ 的二阶导，乘 $A^2Y^{2A-k}$。第一极点按
$$
 C_*\sum_{j\ge1}v^{(j-1)k}Y^{jk}[1-(vY)^s]
$$
展开，因 $vY\le.44$ 可逐项微分。每项的括号给
$jk(jk-A)-(vY)^s(jk+s)(jk+s-A)$，均为正（两乘积之比随 $j$ 增）。只留首项，另用 $g_c''\ge0,\ g_c'\le1$，得到所求量不小于
$$
 C_*[k(k-A)-(vY)^s n(n-A)]
       -\phi s(A-s)Y^{s-k}-2(A+2)\lambda t^2 Y^{A+2-k} >0 .
$$
第一项在 $n=6$ 时至少 $(5/6)[(39/8)(23/8)-.44\cdot24]>2.8$，$n=8$ 时用 $(vY)^s\le1/8$ 得至少 $10$。第二项绝对值分别至多 $1.6,.72$，第三项小于 $.001$。在 $Y=1$ 有双零，故本段成立。

若 $Y\ge4,\ y\le1/32$，用 $[1-z^s]/[1-z^k]\ge s/k$（$0\le z\le1$，对 $z^k$ 用凹切线）。当 $vY\le1$，第一极点除 $t^A$ 后至少 $Y^k/6$，而 $k-A\ge23/8$；当 $vY\ge1$，第一极点在原尺度至少 $y^s/5$，而 $A-s\ge7/8$。两者分别已超过本尺度的负项绝对值，因 $(7/3)(1+1/32^2)<4^{23/8}/6$ 且 $(7/3)(1+1/32^2)32^{-7/8}<1/5$。

### 5.3 高端至无穷

若 $y\ge1/32$，用 $g_l,g_j$ 在 $x=1$ 的凸切线。令 $U=\log y,\ a_1=p_1/s,\ c_0=f_1-a_1+Et^A$。则 $\Pi(y)/y^m$ 至少为
$$
 Z(U)=c_0 y^{-m}+a_1 y^{s-m}+\alpha+\beta y^m
       -\lambda (b_0/y+a_0 y).
$$
有 $Z(0)=Z'(0)=0$。$c_0\ge-l^s-\eta j^s$，从而 $c_0 y^{-s}>-.016$。置 $D_*=m-s\ge15/8$，得
$$
 y^{D_*} Z''(U)\ge .999D_*^2-.016m^2+\beta m^2 y^{m+D_*}
                     -\lambda y^{D_*-1}(1+y^2)>0.
$$
前两项和大于 $3.36$。$y\le4/5$ 时负项绝对值小于 $(7/3)(.83)(1+.64)$。$4/5\le y\le1$ 时负项绝对值至多 $14/3$，第三项分别至少 $.60\cdot9\cdot(4/5)^5,\ .49\cdot16\cdot(4/5)^7$。$y\ge1$ 时 $\beta m^2>2\lambda$，且 $m>1$。这证明高端，包括无穷远，完成 (4)。

