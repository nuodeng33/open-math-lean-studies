# R11：保留真实配对节点的一阶数据的有理下证书

**范围。** [L18b](L18b-lower-open-window.md) §2 的连续低指参数取 $3\le q\le4$，写
$$
 \delta=2/q,\qquad m=2+\delta,\quad n=2-\delta,\quad
 e=2\delta-1\in[0,1/3],\qquad r=t^2,\quad 0<t<1 .
$$
本稿给出 $F,Z$ 两类变分通用的有限次数多项式**充分条件**；是针对整个谱轴、不是在谱轴取样的下证书。参数 $t$、行权和 $q$ 本身仍须另证覆盖。这里不宣称 $3/2\le p\le8/5$ 的下界已证。经典证明，未 Lean。

## 1. 保 jet 的两点投影

置 $z=\sqrt{x}$。先令 $0<e<1$。对任意 $j\ge0$，记
$$
 H_j(z)=\frac{z^e-j^e}{z-j}
       =\int_0^\infty\frac{d\mu_j(s)}{z+s},\qquad
 d\mu_j(s)=\frac{\sin(\pi e)}{\pi}\frac{s^e}{s+j}\,ds .             \tag{1}
$$
这里 $z>0$，在 $z=j$ 取连续值；积分式是 $x^e$ 的 Euler 积分作一次差商，$j=0$ 也收敛。令 $a_1=t,a_2=1$，
$$
 y_i=H_j(a_i),\qquad M_{ik}=-[a_i,a_k]H_j,\qquad
 N_{ik}=[a_i,a_k](z H_j(z)),\qquad
 \widehat H_j(z)=y^\top(zM+N)^{-1}y=\frac{P_j(z)}{Q_j(z)}.       \tag{2}
$$
方括号为合流差商；$P_j=y^\top\operatorname{adj}(zM+N)y$ 次数至多一，$Q_j=\det(zM+N)$ 次数至多二。两矩阵分别为函数 $v_i(s)=1/(s+a_i)$ 关于 $d\mu_j$ 和 $s\,d\mu_j$ 的 Gram 阵，均正定，因为两函数线性独立且密度严格正。故 $P_j,Q_j>0$ 在 $[0,\infty)$ 成立。

**关键不等式和等号。**
$$
 H_j(z)-\widehat H_j(z)
   =\min_{c\in\mathbb R^2}\int_0^\infty (z+s)
        \left(\frac1{z+s}-c_1 v_1(s)-c_2 v_2(s)\right)^2 d\mu_j(s)\ge0. \tag{3}
$$
确实展开平方的常数、线性和二次项正好为 $H_j(z),-2c^\top y,c^\top(zM+N)c$。取 $c$ 为标准基向量，在两个节点分别取到等号，而差是正半轴上的可微非负函数，因此这两处一阶导也相同。其余正点严格，因为三个不同负极点的简单分式线性独立。

## 2. 同一有理替换同时控制 F 和 Z

对 $j>0$ 令
$$
 D_j(x)=\frac{x^\delta-j^{2\delta}}{x-j^2}
       =\frac{j^e+zH_j(z)}{z+j},\qquad
 \widehat D_j(x)=\frac{j^e+z\widehat H_j(z)}{z+j}.
$$
由 (3) 与幂凹性，$0<\widehat D_j\le D_j\le j^{2\delta-2}$。在 $r,1$ 有相同的函数值和对 $x$ 的一阶导数。这个写法使 $j=t$ 或 $j=1$ 时也不用把零除以零。

采用 [L18b](L18b-lower-open-window.md) (2)–(3) 的单项函数，第二式以 $\ell=j^{2\delta}$ 记，即 $\ell^{q-1}=j^{2n}$。对 $x>0$，
$$
 \begin{aligned}
 G_j(x)&=\frac{x^m j^{-2\delta}-x^2}{x^m-j^{2m}}
     =\frac{x^2 D_j(x)}{j^{2\delta}(x^2D_j(x)+j^{2\delta}(x+j^2))},\\
 Z_j(x)&=x^n\frac{x^\delta-j^{2\delta}}{x^n-j^{2n}}
     =\frac{x^2 D_j(x)}{x+j^2-j^{2n}D_j(x)},\\
 Z_0(x)&=x^\delta=z^2 H_0(z).
 \end{aligned}                                                      \tag{4}
$$
两式右侧均随 $D_j$ 递增；第二式分母至少 $x$。在各自右侧换为带帽量，所得 $\widehat G_j,\widehat Z_j,\widehat Z_0$ 均为**下界**，且在 $r,1$，两式中的函数值和导数完全不变。零处全部取连续值零。$e=0$ 时直接用 $D_j=1/(z+j)$、$Z_0=z$，无需 (2)，取原函数即精确有理式，退回 [L18](L18-paired-lower.md) 的 $q=4$。

具体地，对 $j>0$ 写 $A_j=j^e Q_j+zP_j$，则
$$
 \widehat G_j=\frac{z^4 A_j}{j^{2\delta}(z^4 A_j+j^{2\delta}(z^2+j^2)(z+j)Q_j)},\qquad
 \widehat Z_j=\frac{z^3 A_j}{(z^2+jz+j^2)Q_j-j^{2n}P_j}.             \tag{5}
$$
后式约掉了公共因子 $z$，剩余分母在 $z>0$ 上严格正；在 $z=0$ 也严格正，因为 $H_j(0)=j^{e-1}>\widehat H_j(0)$，由 (3) 取 $z=0$（$j>0$ 时积分仍收敛，$1/s$ 不属于该二维张成）。另 $\widehat Z_0=z^2P_0/Q_0$。

## 3. 与配对判据的衔接

[L18](L18-paired-lower.md) (7) 所需 $f'(r)>r f'(1)$ 对上述各真实项成立。对 $G_j$，由 $s_0=2/m\in(0,1)$ 的对数势单极积分，其导数除以 $x$ 为
$$
 c_m x^{m-2}\int_0^\infty
 \frac{\xi^{s_0}\,d\xi}{(\xi+j^{2m})(\xi+x^m)^2}
 =c_m\int_0^\infty\frac{v^{s_0}\,dv}{(x^m v+j^{2m})(v+1)^2},
$$
其中 $c_m>0$，代 $\xi=x^m v$ 幂次恰消。它严格递减。对 $Z_j$，在变量 $x^n$ 上将 (1) 用于指数 $\delta/n$，得
$$
 \frac{Z_j'(x)}x=c_n x^{n-2}\int_0^\infty
 \frac{\xi^{\delta/n}\,d\xi}{(\xi+j^{2n})(\xi+x^n)^2}\qquad(c_n>0),
$$
亦严格递减，$Z_0$ 直接成立。所有求导都在正紧区间有可积支配。

对任意可用变分 $f$，若其是 (4) 的非零非负组合，记逐项相同权替换所得为 $\widehat f$；不要求 $\widehat f$ 本身来自可用势。由同一阶数据，
$$
 q_f=q_{\widehat f},\qquad
 \Pi_{f,b}(x)-\Pi_{\widehat f,b}(x)=f(x)-\widehat f(x)\ge0 \quad(b>0).
$$
故只须以 (5) 的正分母通分。若通分后分母为 $D(z)$，取
$$
 P(z)=\frac{D(z)(z^2+b)\Pi_{\widehat f,b}(z^2)}{(z-1)^2(z-t)^2}.
$$
分子两重零使它是多项式，$\deg P\le\deg D+2$；验 $P\ge0$ 在 $z\ge0$ 即可。特别地双极 F 和两项 Z 的次数分别至多 $14,8$。若由真实 $q_F>0>q_Z$ 取 $q_F Z-q_Z F$，则 $q_f=0$，$z^2+b$ 不必乘入，次数至多 $18$。也可分开验证两个变分在**同一**虚移位处的符号，再如 [R09](R09-long-row-virtual-shift.md) 消去虚移位。参数中的实数幂仍保留，其范围必须单独严格控制；次数上界和节点恒等式不代表已证明所有参数的非负性。
