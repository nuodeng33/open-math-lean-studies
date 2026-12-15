# L13c：所有 $3/2\le p<2$ 的近等长、近正交原下界

**定理。** 固定任意实数 $3/2\le p<2$，存在仅依赖 $p$ 的 $\epsilon_p>0$，使任意有限复矩形两行块阵 $T$ 的非负压缩表 $C_{\rm orig}=(\|T_{ij}\|_p)$ 只要两行 $a_1,a_2$ 非零且
$$
   \left|\|a_1\|_2/\|a_2\|_2-1\right|\le\epsilon_p,\qquad
   \frac{\langle a_1,a_2\rangle}{\|a_1\|_2\|a_2\|_2}\le\epsilon_p,
$$
就有
$$
                         \boxed{\ \|T\|_p\ge\|C_{\rm orig}\|_p\ }.
$$
行长用欧氏范数，其余用 Schatten 范数。**不限列数、块尺寸、秩、各列方向、最小质量、真梯度符号及各组净质量。** 这把 [L13b](L13b-balanced-signed-window.md) 仅在 $8/5$ 左侧的开窗拓展至每个固定低指数；不声称宽度沿 $p\uparrow2$ 一致，也不声称已经去掉近等长或近正交条件。采用 [L08h](L08h-harmonic-splitting.md) 的谐分裂与 [L08j](L08j-all-orthogonal.md) 的高阶迹余差。独立于 L13a 的多项式证书。经典证明，未 Lean，不主张首创。

## 1. 用于异组负槽的标量命题

令
$$
 q=p/(p-1),\qquad K=2/(q-2)\ge2,\quad t=K+1,\quad
 G_\alpha(w)=\frac{w^\alpha-1}{w-1},\qquad
 H_a(w)=\frac{G_K(aw)}{G_K(a)},\quad \omega=H_a'(1).
$$
取连续延拓。令
$$
        \chi(w)=\frac{t w^{K/2}}{G_t(w)},\qquad
        \chi(0)=\chi(+\infty)=0 .
$$
对充分小的 $\epsilon>0$，设
$$
 |a-1|+|B_0-1/K|\le\epsilon,\qquad
 0\le n\le B_0,\quad p_0=1+n,\quad v=n^2/B_0,\quad c=1+v,\quad m=v/c.
$$
设有限正质量 $\pi_j$ 和正数 $u_j$ 满足
$$
       \sum\pi_j=1,\qquad
       \sum\pi_j/u_j\le (1+\epsilon)/(K p_0^2).
$$
则存在实数 $r_j$，使
$$
 \sum\pi_j r_j=\omega+Kn,\qquad
 |r_j|\lesssim1,\quad c+r_j\gtrsim1,\quad u_j-r_j\gtrsim u_j .
 \tag{1}
$$
以下常数可只依赖于 $K$。置 $w=x/y$，
$$
 \begin{aligned}
 \theta_j&=(u_j-r_j)/(c+u_j),\qquad
 \Phi_j(x,y)=(\theta_j x^t+(1-\theta_j)y^t)^{1/t},\\
 g(w)&=p_0-n\chi(w)w^{K/2},\\
 d_j(x,y)&=(c+u_j)\Phi_j(x,y)-u_j x-v\chi(w)^2 y,\\
 J_j(x,y)&=(c+u_j)\Phi_j(x,y)-(u_j-r_j)x-(c+r_j)y .
 \end{aligned}
$$
对所有 $x,y\ge0$ 有某个 $c_*>0$ 使
$$
 \begin{aligned}
 \sum_j\pi_j\frac{g(w)^2 y^K}{d_j(x,y)}
    &\le y^{K-1}H_a(w)-c_*(x-y)^2(x+y)^{K-3},\\
 d_j(x,y)&\gtrsim x+y,\qquad 0\le J_j\lesssim d_j,\\
 \frac{J_j g(w)^2 y^K}{d_j^2}
        +y^{K-1}\left(1-\frac{g(w)y}{d_j}\right)^2
    &\lesssim (x-y)^2(x+y)^{K-3}.
 \end{aligned}\tag{2}
$$
轴上取齐次连续延拓；$g(\infty)=p_0-nt$，双零项置零。总质量有正下界的一批列满足 $u_j\gtrsim1$，由谐预算立即得到。

**Schur 核。** $\chi(x/y)$ 在任意正谱点上是对角为一的 Gram 核。确实
$$
 \chi(x/y)=t(xy)^{K/2}[x^t,y^t]X^{1/t}
 =t c_t(xy)^{K/2}\int_0^\infty
                   \frac{\ell^{1/t}}{(x^t+\ell)(y^t+\ell)}\,d\ell,
$$
方括号是差商，$c_t$ 同 L08h §2 的幂积分。添入零谱用零向量，包括双零。故双谱基上逐项乘 $\chi$ 收缩所有 Schatten 范数，与 L13b §2 的夹乘和插值相同。又
$$
 0\le\chi\le1,\qquad
 1-\chi(w)\lesssim\frac{(w-1)^2}{(w+1)^2},\qquad
                      \frac{\chi(w)^2}{w}\le\frac32 \quad(w>0).
 \tag{3}
$$
前两式用 $\chi(w)=t\sinh(\tfrac12\log w)/\sinh(\tfrac t2\log w)$ 及在 $1$ 对称光滑。最后一式因 $\chi$ 随 $t$ 递减，只需 $9w/(1+w+w^2)^2\le3/2$。最大点满足 $3w^2+w-1=0$，此时 $(1+w+w^2)^2-6w=(52-118w)/27>0$，因为该正根小于 $26/59$。

## 2. 带偏移的谐分裂

以下用 $z=u/c,\ r'=r/c$，暂以 $R$ 记 $r'$，谐变量 $h=1/z$。令
$$
 \begin{aligned}
 d(w)&=(1+z)(\theta w^t+1-\theta)^{1/t}-zw,\qquad
 \theta=(z-R)/(1+z),\\
 F_m(h,R;w)&=\frac{1}{d(w)-m\chi(w)^2},\qquad
 R_D(h)=z-(z+D)^t/(1+z)^K .
 \end{aligned}
$$
这里 $d_j(w,1)=c(d(w)-m\chi(w)^2)$。取 $D_0=17/100$。只要
$$
        0\le m\le\frac{101}{100t},\qquad -1<R\le R_{D_0}(h),
$$
则 L08h (6) 的分摊引理对 $F_m$ 仍成立：给定 $h_j>0,\ \sum\pi_j h_j\le h$，可选 $R_j$ 使
$$
 \sum\pi_j R_j=R,\quad -1+e^{-tK}(1+R)\le R_j\le R_{D_0}(h_j),\quad
 \sum_j\pi_j F_m(h_j,R_j;w)\le F_m(h,R;w)
                  \quad\text{同时对所有 } w>0.
 \tag{4}
$$

先核分母。写 $R=R_D(h)$，$D\in[D_0,1]$（容许 $R=-1$ 作边界），
$$
 s=(z+D)/(1+z),\qquad U=(s^t w^t+1-s^t)^{1/t},\qquad
 1+R=(1-D)G_t(s),\qquad d=(1+z)U-zw.
$$
当 $0<w\le1$，由幂平均 $d\ge w+(1+R)(1-w)$，故
$$
 d-m\chi^2\ge (1-101/200)w+(1+R)(1-w).
$$
当 $w\ge1$，由 $U\le w$ 及 $U^t-(sw)^t=1-s^t$，
$$
 d\ge Dw+\frac{1+R}{t} w^{1-t}
     \ge \frac16 w+\frac5{6t}w^{1-t}.
$$
最后用 $1+R\ge1-D,\ D\ge1/6$。右端乘 $t$ 在正轴的最小值为
$\frac{t^2}{6(t-1)}(5(t-1)/t)^{1/t}>11/10$：其对数导数为
$(t-1-\log(5(t-1)/t))/t^2>0$，在 $t=3$ 直接算。于是 $d-m\chi^2\gtrsim d\gtrsim w$。这也保证了 L08h 网格过程所需的每个固定 $w>0$ 上的三阶光滑性。

**方向 Hessian。** 用 L08h §2 的同一切线 $(1,R_D'(h))$，保留 Stieltjes 估计中未用的二阶余量。写
$$
 \lambda=\frac z{1+z}=\frac{s-D}{1-D},\qquad A'=\frac wU,\quad
 b=s A'\in(0,1),\quad B'=\frac{s^{t-1}((A')^t-1)}{G_t(s)},\qquad
 \zeta=\frac{m b\chi(w)^2}{w}.
$$
以下先取 $D<1$。因 $m\chi^2$ 与 $(h,R)$ 无关，沿用 L08h §2 的微分，所需方向二阶导非正恰为
$$
 \frac{\lambda(1-A'+B')^2}{1-\lambda b/s-(1-\lambda)\zeta/s}
       +\frac K2\lambda(B')^2\le1-A'+((A')^t-1)/t.
 \tag{5}
$$
记
$$
 L(s)=\frac{G_t'(s)}{t s^{t-1}}
      =\frac K{s}\int_0^1 x\left(x+\frac{1-x}s\right)^{t-2}dx
      \ \ge\ \frac K{2s},
 \qquad W=\frac{G_t(s)-G_t(b)}{s^t-b^t}.
$$
重合时取差商极限。L08h (5) 的证明在末步放松前给出
$$
 (1-b)\left(1-\frac{G_t(b)}{G_t(s)}\right)^2+
 L(s)\left(\frac{b^t-s^t}{G_t(s)}\right)^2
     \le s-b+\frac{b^t-s^t}{t s^{t-1}} .
 \tag{6}
$$
确实对 $H(X)=1/G_t(X^{1/t})$ 有 $L(s)=-H'(s^t)/H(s^t)^2$。同一 Stieltjes 积分对两分母作 Cauchy–Schwarz，得到
$([s^t,b^t]H)^2\le H'(s^t)H'(b^t)$，故 $W^2\le L(s)L(b)$。

把 (5) 同乘 $s$，第一项相对 (6) 的第一项多出比例
$$
           \frac{(1-\lambda)(\zeta-D)}
                       {s-\lambda b-(1-\lambda)\zeta};
$$
第二项把 $L(s)$ 换成 $K\lambda/(2s)\le\lambda L(s)$。故 $\zeta\le D$ 时立即成立。若 $\zeta>D$，把第一项的额外量与第二项节省的
$(1-\lambda)L(s)((b^t-s^t)/G_t(s))^2$ 比较，用 $W^2\le L(s)L(b)$ 即知只需
$$
          (\zeta-D)\left[\frac{1-s}{1-b}+(1-D)L(b)\right]\le s-D.
 \tag{7}
$$
下节验证 (7)。$D=1$ 处用连续性。于是方向引理成立。固定 $h$，$d$ 关于 $R$ 凹，故 $F_m$ 关于 $R$ 凸；固定 $R$，$d$ 随 $z$ 不减。现在 L08h §3 的网格分裂、两出口条件均值、$1+R$ 的下出口保留和上出口下界、欠预算补齐，均可原样使用：分裂曲线及其导数不变，分母正性与所用方向 Hessian 已如上核对。由此得 (4)。

## 3. 校验 (7) 的两个方向

置 $\eta=1/100,\ e=D/(1+\eta)\ge1/6,\ \zeta_0=\zeta/(1+\eta)$。只需看 $\zeta_0>e$。当 $b\le s$，由 (3) 有 $\zeta_0\le 3b/(2t)\le s/2$；当 $b\ge s$，则 $w\ge1,\ U\ge1$，从而 $\zeta_0\le s/t\le s/3$。两种情形都有 $e<s/2$，于是 $s-D\ge(1-\eta)(s-e)$。故只需
$$
 \frac{\zeta_0-e}{s-e}
       \left[\frac{1-s}{1-b}+(1-e)L(b)\right]\le\frac{24}{25}
                                           <\frac{1-\eta}{1+\eta}.
 \tag{8}
$$
两种情形共用
$$
        L(b)\le\frac{t-1}{6b}(2+b^{2-t}).
 \tag{9}
$$
这是在积分式中以端点弦线从上估计凸函数 $(x+(1-x)/b)^{t-2}$。

**情形一：$b\le s$。** 令 $M_*=3/2$。此时 $M_* b/t>e,\ b>t/9$。由 (9)，
$$
 \frac{(M_* b/t-e)(1-e)L(b)}{b(1-M_*/t)}
 \le \frac5{216}\frac{t-1}{t-3/2}
          (9-t x)(2x+x^{t-1}),\qquad x=1/b\in[1,9/t).
$$
这里用了 $e\ge1/6$。右边有严格上界 $23/25$。确实
$$
 2x(9-tx)\le \frac{81}{2t}\le\frac{27}2,\qquad
 x^{t-1}(9-tx)\le\frac9t\left(\frac{9(t-1)}{t^2}\right)^{t-1}
      \le \exp(9/\mathrm e-2/3)<16 ,
$$
第二个极大值用正轴微分，再用 $t\log(9/t)\le9/\mathrm e$ 及
$\log(1-1/t)\le-1/t$；$\mathrm e=\exp(1)$，最后也可用 $9/\mathrm e<10/3,\ \log2>2/3$。结合 $(t-1)/(t-3/2)\le4/3$ 有
$\frac5{216}\frac43(\frac{27}2+16)<23/25$。因此 (8) 左边至多
$$
 \frac{M_* b/t-e+(23/25)b(1-M_*/t)}{b-e}
 \le 1-\frac{2}{25}(1-M_*/t)\le24/25.
$$

**情形二：$b\ge s$。** 有 $w\ge1,\ s>te$，且
$$
 \frac{1-s}{1-b}=U^t\frac{G_t(b)}{G_t(s)}\le w^t
$$
因为 $G_t(b)/b^t\le G_t(s)/s^t$，可由积分式直接看出。于是
$$
 (\zeta_0-e)\frac{1-s}{1-b}\le
           \left(\frac{1}{tw}-\frac16\right)w^t\le\frac{16}{81}.
$$
最后一个极值在正轴 $w_*=6(t-1)/t^2$ 处为 $w_*^{t-1}/t^2$。
$w_*^{t-1}$ 对 $t\ge3$ 递减，因为其对数导数
$\log(6(t-1)/t^2)-1+2/t\le\log(4/3)-1/3<0$。故 (8) 第一项至多 $16/27$，这里 $s-e>(t-1)e\ge1/3$。

又 $L(b)\le L(s)$ 由积分式，且
$$
 s^{2-t}\le (6/t)^{t-2}\le\exp(8-4\sqrt3)<3.
$$
中间用 $\log x\le x-1$ 及 $t+12/t\ge4\sqrt3$，最后用
$\log3>2(1/2+(1/2)^3/3)=13/12$。由 $s-e\ge(1-1/t)s$，
$$
 \frac{s/t-e}{s(s-e)}\le \frac{s-te}{(t-1)s^2}
                            \le\frac1{4te(t-1)} .
$$
代入 (9)，(8) 第二项至多 $5(1-e)/(24te)\le25/72$。两项之和小于 $24/25$。至此 (7) 已证。

## 4. 单点严格切线和分摊

取
$$
   Z=\frac{K p_0^2}{(1+\epsilon)c},\qquad
   R=\frac{\omega+Kn}{c},\qquad h_*=1/Z.
$$
先令 $\epsilon=0,\ a=1,\ B_0=1/K$，则 $v=Kn^2,\ 0\le n\le1/K$，
$$
       K\le Z\le t,\qquad R=(Z-1)/2,\qquad
       \theta=(Z-R)/(1+Z)=1/2.
$$
此时 $m\le1/t$ 且 $D=(1+Z)2^{-1/t}-Z>17/100$。确实最差 $Z=t$，函数 $(1+t)2^{-1/t}-t$ 在 $t\ge3$ 递增：令 $x=\log(2)/t$，导数符号为 $1+x+x^2/\log2-e^x>0$，因 $0<x<1/4$ 时 $e^x\le1+x+x^2$。在 $t=3$ 直接立方比较。

关键恒等式为
$$
 v\chi(w)^2+\frac{g(w)^2}{H_1(w)}
 = (1-Kn)^2\frac{K}{G_K(w)}
        +Kn(2-(K-1)n)\frac{t}{G_t(w)} .
 \tag{10}
$$
展开并用 $G_t=G_K+w^K$ 即得。右边两个权非负，权和为 $c$，分别乘 $K,t$ 后和为 $Kp_0^2=c Z$。令 $M_t(w)=((1+w^t)/2)^{1/t}$。对 $\alpha=K,t$ 分别有
$$
      (1+\alpha)M_t(w)-\alpha w\ge \frac{\alpha}{G_\alpha(w)}.
 \tag{11}
$$
两式均在 $w=1$ 相切、二阶差严格正；在其余 $w\ge0$ 严格。$\alpha=K$ 正是 L08h §4 的 $a=0,b=1$ 特例。$\alpha=t$ 时等价于
$$
 M_t(w)\ge\frac{t}{t+1}\frac{w^{t+1}-1}{w^t-1}
              =\int_0^1(1-\xi+\xi w^t)^{1/t}\,d\xi .
$$
这是严格 Jensen，不等两点取严格；在 $w=1$ 的二阶差严格正由 $X^{1/t}$ 在 $X=1$ 的严格负二阶导及 $\int_0^1(\xi-1/2)^2d\xi>0$。

由 (10)–(11) 有
$$
             H_a(w)-\frac{g(w)^2}{c}F_m(h_*,R;w)
                     \gtrsim (w-1)^2(1+w)^{K-3}.
 \tag{12}
$$
确实在上述中心参数，(11) 按 (10) 两系数相加得
$c((1+Z)M_t-Zw)\ge v\chi^2+g^2/H_1$，恰给 (12) 的严格性和切点二阶差。无穷端 $g$ 有界，$F_m=O(1/w)$，而 $H_a$ 首项为正。将差除以右边的形状权，在 $w=1$ 以二阶差连续延拓，连同 $w=0,\infty$ 一起紧化。这证明中心参数的统一正下界。

现在允许小 $\epsilon>0$ 和 §1 所有参数。$m\le101/(100t)$、$D\ge D_0$ 及 $1+R\gtrsim1$ 由连续性保持。因
$$
 \chi(1)=1,\quad\chi'(1)=0,\quad g(1)=1,\quad g'(1)=-Kn/2,\quad
 c(d(1)-m)=1,\quad c\,d'(1)=-cR,
$$
(12) 的左边在 $1$ 仍为零且一阶导恰为 $\omega-(cR-Kn)=0$。所以紧化后的连续性和严格余量保持，(12) 对全部所述参数成立。这里 $n\le B_0$ 允许小幅变化；参数趋于中心时其所有极限均在 $[0,1/K]$。

最后取 $h_j=c/u_j$，有 $\sum\pi_j h_j\le h_*$。以 (4) 取 $R_j$，令 $r_j=c R_j$，即得 (1)，因为 $z_j-R_j\ge(z_j+D_0)^t/(1+z_j)^K\gtrsim z_j,\ z_j=u_j/c$。由 (12)、(4) 得 (2) 首式。§2 分母下界与 $1+R_j\gtrsim1$ 给 $d_j\gtrsim x+y$。$J_j\ge0$ 是幂平均；$J_j=d_j+r_jx-(c+r_j)y+v\chi^2y$，故 $J_j\lesssim d_j$。在 $x\asymp y>0$，$J_j$ 关于 $x$ 在 $x=y$ 有双零且二阶导 $\lesssim1/y$，由 L08h 末段同一计算及 $(c+u_j)(1-\theta_j)=c+r_j\lesssim1$。$d_j(y,y)=y$ 且在该区间一阶导有界，$g(1)=1$ 且同样光滑；故得 (2) 末式。其余区域由 $g$ 有界和 $d_j\gtrsim x+y$ 直接得出。标量命题证毕。

## 5. 回到原下界

逐项注明与 L13b 的接口，以防将上界定权对偶当成原下界。沿用 L13b §§1–4，唯一需要的指数改变是固定 $K\ge2$。在 $V=J_p(C_{\rm orig})$ 下，$VV^\top=(C_{\rm orig}C_{\rm orig}^\top)^{p-1}$，归一化后仍是对角接近一、非负非对角趋零。沿用
$$
       M=(VV^\top)^{1/K}=\begin{pmatrix}A&k\\ k&B\end{pmatrix},
       \qquad H=(VV^\top)_{12}/k ,
$$
$k>0$ 时 $A,B$ 近一、$H$ 近 **$K$**。$k=0$ 仍用 L13 §1。符号两组净质量均非负时，直接用 L08j 的带符号推论。否则按 L13b §1 交换组并配平，保留 $E$ 组正质量 $p_0=1+n$、$G$ 组净负质量 $-n$。设 $a_V,d_V$ 是 $V$ 两行长度，最大值归一到一。L13b §2 恰给
$$
   B_0=\frac{a_V^2}{BH},\quad a=\frac AB,\quad
   0<n\le B_0,\quad v_{\rm act}\ge n^2/B_0,\qquad
   \sum\pi_j/u_j\le\frac{d_V^2}{p_0^2 AH}.
$$
这些满足 §1 假设，因为行长比趋一，余弦趋零。取 L13b 中的 $\lambda_j=1,\ c_j=1,\ v_j=v$，而 $r_j$ 由本稿 (1) 给出，**不再逐列令它等于 $\omega+Kn$**。以 (3) 的新核对每个保留负槽作试探 $N_\ell=(\mathcal L N_j)^*$，概率 $\pi_j$；$v-n\le0$ 仍使收缩替换成为下界。这里按 L13 §1 先固定正形状、最小化包罚目标中负形状，才在该点固定对偶谱测试阵并对负试探取平均，顺序未变。

L13b (3)–(4) 配出 $T_j'$ 后，常数项只要求 $\sum\pi_j r_j=\omega+Kn$，像 (1) 那样精确满足；L13b (5)–(6) 恰由 (2) 及 $u_j-r_j\gtrsim u_j,\ 1+v+r_j\gtrsim1$ 得出。因此即便部分 $r_j<0$，仍有
$$
       \mathcal E_0=\sum\pi_j T_j'+\|P^\nu C-C Q^\nu\|_2^2,\qquad
       \nu=(t-2)/2 ,
$$
受保留主式的固定倍数控制。这里 $P,Q,C$ 是 L13b §1 对偶正阵的两个对角形状和交叉测试块。锚定和半正定性恢复 L13b (7)，对 $t>4$ 的有效性已于 L08j §5 逐项核准。L13b (8) 只用 Schur 收缩及 $1-\chi\lesssim (x-y)^2/(x+y)^2$，均由 (3) 保证。故 L13b (9) 的主槽误差仍为相对的 $O(k^{1/t})$，用到 $t\ge3$。

剩余迹项 $\Omega$ 对 $3\le t<4$ 用 L08g §3，下界为 $-O(k^2)\mathcal E_0$；$t=4$ 用 L08e 的直接平方；$t>4$ 用 L08j (2) 得 $-O(k^{2/t})\mathcal E_0$。后者只要求 L13b (7) 给出的三个量，并未要求残余正质量重建 $M$。故每个固定 $p$ 取足够小的 $k$ 即可全部吸收。按 L13b §4 回到固定测试阵的真极大点，再按 L13 §1 回代得原下界。证毕。

**边界。** 本篇在低指无需真梯度符号假设，但仍需行长比近一、夹角近直角。没有使用两列上下界等价，也没有将多列负槽替换成逐项绝对值。
