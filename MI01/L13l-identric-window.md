# L13l：由 identric mean 的严格凹性得到 $p\uparrow2$ 的完整近正交指数窗

**定理。** 给定 $0<\delta\le1$。存在 $p_0(\delta)<2$，使每个固定
$p_0(\delta)\le p<2$ 都有 $h_0(p,\delta)>0$，满足下述结论。
任意有限相容的两块行、任意多块列的复矩形块阵 $T$，设
$$
 C_{\rm orig}=(\|T_{ij}\|_p),\quad V=J_p(C_{\rm orig}),\qquad
 J_p:\ s\longmapsto s^{p-1}\quad\text{作用于奇异值}.
$$
若 $V$ 两行非零、长度比在 $[\delta,\delta^{-1}]$，行余弦 $h\le h_0(p,\delta)$，则
$$
                    \boxed{\ \|T\|_p\ge\|C_{\rm orig}\|_p\ } . \tag{1}
$$
不要求 $V$ 逐项非负，不限正负列数、斜率或块秩。也可在原表 $C_{\rm orig}$ 上指定固定正行比紧界和充分小的余弦，调整所取的阈值即可。

这里**指数窗允许依赖行比下限 $\delta$**；对于每个固定 $p$，角宽还可依赖 $p$。不提供数值 $p_0$，不声称一切 $K\ge8$、行比退化、全角或 MI-01 已解决。以下为经典推导，未 Lean，未主张首创。

## 1. 唯一要补的半轴及紧参数

用 [L13k](L13k-scalar-budget.md) 及 [L08r](L08r-jacobi-remainder.md) 记号：
$$
 \begin{gathered}
 K\ge8,\qquad t=K+1,\quad p=2t/(t+1),\quad\theta=1/t,\quad\eta=K/t,\quad
 G_d(v)=\frac{1-v^d}{1-v},\\
 0<a\le1,\quad b=a^K,\quad G=G_K(a),\quad
 g=G+\sigma b,\quad m=\sigma b/g,\quad E=m(1-\sigma),\quad Z=ag,\\
 \omega=aG_K'(a)/G,\qquad C=1+(1-m)\omega+K m .
 \end{gathered}
$$
$C$ 为标量。以下连续取所有可去值。固定 $L>0$，设
$$
        0\le\alpha=-K\log a\le L,\qquad 0\le\sigma\le1 .
$$
任取 $z_j>0,\ \pi_j>0,\ \sum\pi_j=1,\ \sum\pi_j/z_j\le (1+\epsilon)/Z$。
仍取统一列权
$$
 \lambda_j=\frac{z_j}{1+z_j},\quad H=\sum\pi_j G_t(\lambda_j),\quad
 b_j=G_t(\lambda_j)/H,\quad 1+r_j=C b_j,\quad e_j=E b_j,\quad
 \beta=\frac Z{1+Z+\epsilon},\quad H_\beta=G_t(\beta)\le H .
$$
末式由 Jensen。**不按谱比重新选这些权。**

[L13kd](L13kd-reciprocal-half.md) 已给出 L13k (6) 在 $0<X\le1$ 的半轴。此文补另一半：对全部实 $K\ge K_0(L)$，$0\le\epsilon\le\epsilon_0(L)$，有
$$
 \boxed{\quad
 \Theta-\sum_j\pi_j\Phi_j
 \ge c_{K,L}\,X(1+X)^{K-1}
           \left(\frac{X-1}{X+1}\right)^2,\qquad
 \Theta=\frac{XG_K(aX)}g,\quad \Phi_j=X F_j(X),\quad X\ge1 .
 \quad} \tag{2}
$$
这里 $c_{K,L}>0$，$F_j$ 是 L13k (5) 的实际标量项。两个半轴的常数可取较小者。新的关键点是按 $u=1/X=e^{-y/t}$ 的**对数尺度**工作，并只对纯向量用 Jacobi 切线；真实双极点只作有量纲的余差控制。

## 2. 极限中心和一致的正分母

写
$$
 f(v)=\int_0^1 e^{-sv}\,ds=\frac{1-e^{-v}}v,\qquad
 J(v)=1/f(v),\qquad \mu=-f'(\alpha)/f(\alpha),\quad \kappa=J(\alpha).
$$
这些函数对所有实 $v$ 光滑，且 $J'(\alpha)=\kappa\mu$。引入
$$
 \mathcal I(z)=\exp J(\log z)
  =e\exp\left(\int_0^1\log(1-s+s z)\,ds\right),\qquad z>0 .
$$
这是常数 $e$ 倍的 identric mean。其严格凹性可直接算出：
$$
       \mathcal I''(z)/\mathcal I(z)
           =-\operatorname{Var}_{s\in[0,1]}
                         \left(\frac{s}{1-s+s z}\right)<0 .
$$
特别在 $z=1$ 仍严格。$\mathcal I(0+)=1$，故在 $z=e^\alpha$ 的切线取到 $0$ 时
$$
               e^\kappa(1-\kappa\mu)>1,\qquad
               f(\kappa)>\mu . \tag{3}
$$
严格性可先在任意半段上积分负二阶导，随后令左端趋零。由紧性余差对 $\alpha\in[0,L]$ 一致。

当 $K\to\infty$，一致有
$$
 \begin{aligned}
 &G/K\longrightarrow f(\alpha),\quad
 g/K\longrightarrow f(\alpha),\quad Z/K\longrightarrow f(\alpha),\quad
 m=O_L(K^{-1}),\quad C/t\longrightarrow\mu,\\
 &t(1-\beta)\longrightarrow \kappa_\epsilon:=(1+\epsilon)\kappa,
 \qquad H_\beta/t\longrightarrow f(\kappa_\epsilon).
 \end{aligned}\tag{4}
$$
例如
$G_K(e^{-v/K})/K=f(v)/f(v/K)$，且
$\omega/K=-\partial_\alpha\log[G_K(e^{-\alpha/K})/K]$；
这也给 $\alpha=0$ 的一致性。后两式用
$\beta=(1+(1+\epsilon)/Z)^{-1}$，$\epsilon$ 取有界区间。

由 (3) 先取充分小的 $\epsilon_0(L)>0$，然后对全部充分大的 $K$，得到
$$
 H_\beta-C\ge c_L t,\quad H\ge H_\beta\ge c_L t,\quad
 0\le tA/H\le tA/H_\beta\le1-c_L,\quad
 A=\frac{C+K E+t\sigma m u-(C-E)u^t}{t} .\tag{5}
$$
允许不同位置的小常数有别。这里 $0<u\le1$，因为
$A=(C-E)(1-u^t)/t+m(1-\sigma+\sigma u)$，故
$0\le A\le C/t+m$。以上严格预算对所有 $y=-t\log u\ge0$ 同时成立，且不取任何列斜率界。

## 3. 真实 Jacobi 表示与大 $y$ 的支配

用 L08r 的 Hilbert 空间、乘法算子 $S$ 和单位常函数 $\mathbf e$。
写 $f_u^{\rm res}(s)=[1+(u^t-1)s/t]^{-1}$ 以免与本稿标量 $f$ 混淆。
记
$$
 \begin{gathered}
 V_\lambda=\mathbf e\mathbf e^*+(1-\lambda)S,\quad
 h_u=A\mathbf e-m f_u^{\rm res},\quad
 P_u=\langle\mathbf e,f_u^{\rm res}\rangle,\qquad
 \mathcal Q(d,V)=d^2 V(I-A d V)^{-1}.
 \end{gathered}
$$
由 L08r (1)–(3)，
$$
 \begin{aligned}
 \Phi_j&=1+b_j(A-2mP_u)+
        \langle h_u,\mathcal Q(b_j,V_{\lambda_j})h_u\rangle,\\
 \|b_j V_{\lambda_j}\|&=t/H,\qquad
 \|V_\beta\|=t/H_\beta,\qquad
 \|f_u^{\rm res}\|_2^2=u^{-K}.
 \end{aligned}\tag{6}
$$
因此 (5) 和 $b_j\le t/H$ 给所用全部 $\mathcal Q$ 的范数一个仅依赖 $L$ 的上界。由 $\sum\pi_j b_j=1$、
$-2mP_u\le0$ 及 $\|h_u\|^2\le2A^2+2m^2u^{-K}$，有
$$
             \sum\pi_j\Phi_j\le C_L(1+u^{-K}/K^2).\tag{7}
$$

若 $y\ge 3(L+1)$，则 $v=K y/t-\alpha\ge y/2$，而
$$
 \Theta=\frac{e^v-1}{ag(1-e^{-v/K})}
        \ge c_L\frac{u^{-K}}{\min(K,y)} .
$$
确实 $e^v=e^{-\alpha}u^{-K}$、$ag\le K+1$，且 $1-e^{-v/K}\le\min(1,y/K)$。
把 (7) 除去此下界得
$$
      \frac{\sum\pi_j\Phi_j}{\Theta}
          \le C_L\left(y e^{-Ky/t}+\frac1K\right).
$$
故可先固定 $Y=Y(L)\ge3(L+1)$，再取 $K$ 一致充分大，使 $y\ge Y$ 时此比值至多 $1/2$。在 $X\ge1$，有
$G_K(aX)\ge(aX)^{K-1}$，$a^{K-1}\ge e^{-L}$，故这个相对余量给出 (2) 所需权（允许常数依赖固定的 $K$）。无须令 $Y$ 随列数、斜率或 $K$ 增大。

## 4. 有界 $y$：只对纯锚点求均值

以下 $0\le y\le Y$，写 $z=1-e^{-y}$。由
$$
 |A-m|\lesssim_L z,\qquad
 \|h_u-(A-m)\mathbf e\|_2
       =m\|\mathbf e-f_u^{\rm res}\|_2\lesssim_{L,Y} z/K ,
$$
及 (6) 的统一算子界，在每一项二次型中把 $h_u$ 换成 $(A-m)\mathbf e$ 都只付 $O_{L,Y}(z^2/K)$。
第二个估计只用 $0\le s/t\le1$ 和 $1-zs/t\ge e^{-Y}$；所以在 $y=0$ 二阶消失，而非一般的绝对小误差。

由 [L08rc](L08rc-jacobi-secant.md) (1) 和 L08r §3，
$$
 \sum\pi_j\langle\mathbf e,\mathcal Q(b_j,V_{\lambda_j})\mathbf e\rangle
         \le\langle\mathbf e,\mathcal Q(1,V_\beta)\mathbf e\rangle .
 \tag{8}
$$
具体地，在 L08r 的切线中取向量 $\mathbf e$，其 $x$ 是
$f_{p_*}^{\rm res}$ 的倍数，$p_*^t=1-(tA/H)(1-\beta^t)$。
L08rc 适用，因为 $tA/H<1$。L08r (5) 求和用
$\sum\pi_j/\lambda_j\le1/\beta$ 及 $H_\beta/H\le1$，再切到列权 $1$；
分母由 (5) 正定。这里**没有**把真实 $h_u$ 当成纯向量。
将 (8) 乘 $(A-m)^2$ 并在中心也恢复真实 $h_u$，得到
$$
 \sum\pi_j\Phi_j\le\Phi_\beta+O_{L,Y}(z^2/K),\quad
 \Phi_\beta=1+A-2mP_u+
        \langle h_u,\mathcal Q(1,V_\beta)h_u\rangle . \tag{9}
$$

## 5. 中心严格二阶余量，包括行比趋于一

在 $0\le y\le Y$，下述极限对 $y$ 按 $C^2$ 收敛，并对上述
$\alpha,\sigma,\epsilon$ 一致：
$$
 \Theta\longrightarrow\frac{f(\alpha-y)}{f(\alpha)},\qquad
 \Phi_\beta\longrightarrow
       \frac{\kappa_\epsilon}
            {\kappa_\epsilon+\log(1-\kappa_\epsilon\mu z)} . \tag{10}
$$
第一式将 (4) 的 $v$ 换为 $\alpha-Ky/t$ 即可。第二式可在 (9) 将
$h_u$ 换成 $A\mathbf e$、去掉 $-2mP_u$；在此紧区这是
$O_{L,Y}(1/K)$ 的 $C^2$ 误差。确实 $f_u^{\rm res}=(1-zs/t)^{-1}$、
$A$ 及所用逆算子至二阶导一致有界，用 (5) 直接求导即可。
余下的纯中心由 L08r (3) 的 $m=0$ 代数恒等式（保持 $A$）
化为
$$
 1+A+A^2\langle\mathbf e,\mathcal Q(1,V_\beta)\mathbf e\rangle
       =\frac{1-\beta}{p-\beta},\qquad
        p=[1-t(1-\beta)A]^{1/t}.
$$
此处 $p$ 暂指正根而非 Schatten 指数。由 (4)–(5)，
$A\to\mu z$ 且根号内一致离零；$t(p-1)\to\log(1-\kappa_\epsilon\mu z)$ 按 $C^2$ 成立。分母乘 $t$ 的极限为正且一致离零，因为
$\mu<f(\kappa_\epsilon)$。即得 (10)。

在 $\epsilon=0$，取 $\mathcal I$ 在 $e^\alpha$ 处的切线，代入 $e^{\alpha-y}$；
由严格负二阶导在 $[e^{-Y},e^L]$ 的紧性，
$$
 e^{J(\alpha-y)}
        \le e^\kappa[1-\kappa\mu z]-c_{L,Y}z^2 .
$$
故
$J(\alpha-y)\le\kappa+\log(1-\kappa\mu z)-c'_{L,Y}z^2$，
转为倒数即 (10) 左右两极限之差至少 $c''_{L,Y} z^2$。
这些常数包括 $\alpha=0$；几何平均的方差在 $e^\alpha=1$ 并不消失。

最后，**有限 $K$、任意上述 $\epsilon$ 下**，有精确同值同斜率
$$
       \Theta(0)=\Phi_\beta(0)=1-m,\qquad
       \Theta'(0)=\Phi_\beta'(0)=(C-tm)/t , \tag{11}
$$
此处以 $y$ 求导。对 $\Theta$ 用 $(1-m)(1+\omega)=C-tm$；
对 $\Phi_\beta$ 用 $h_1=0,\ \partial_y P_u|_0=K/(2t)$ 和
$\partial_y A|_0=(C-m)/t$，前者由 L08r (1) 或直接积分。
故先借 (10) 极限对 $\epsilon$ 的 $C^2$ 连续性缩小 $\epsilon_0(L)$，
再取 $K$ 一致充分大，便能保留正的二阶余量：
$\Theta-\Phi_\beta\ge c_{L,Y}z^2$。这一步是因为差及其一阶导在零点恰消，
二阶导的统一误差只付 $o(1)y^2$，且 $y^2\asymp_Y z^2$。
由 (9) 吸收剩余误差。此紧区 $1\le X\le e^{Y/t}$，
$z\ge(X-1)/(X+1)$，所以对每个固定 $K$ 仍给 (2)。
与 §3 选定的 $Y$ 对接，即证全部 $X\ge1$。所有阈值先固定 $L$，
再固定 $Y(L)$，最后选 $\epsilon_0(L),K_0(L)$，独立于实际的斜率分布。

## 6. 回到真实下界

按 [L13f](L13f-net-negative-shorter-row.md) 的既有归约，净负在短行或两组净质量非负时已有结论。余下按该稿 §1 排列，使
$M=(VV^\top)^{1/K}$ 的两个对角 $A_0,B_0$ 满足 $a=A_0/B_0\le1$。
长行归一后，在 $h=0$ 有 $a^K$ 等于短行长度的平方，因此至少为 $\delta^2$。对每个固定 $K$，由该紧集上的连续性，$h$ 充分小时
$a^K\ge\delta^2/2$。故取 $L=\log(2/\delta^2)$ 即可，不要求这一步的角宽与 $K$ 无关。

按 L13f (2) 和 [L13d](L13d-signed-zero-neighborhood.md)，净负的缺损充分小时已有结论，否则对固定 $p,\delta$ 可取 $\sigma$ 在 $(0,1)$ 的正紧子集上，谐预算扰动 $\epsilon=O(k^2)$ 可任意小。现在取任意固定 $K\ge K_0(L)$。
由 (2) 与 L13kd 的另一半，L13k (6) 对同一分摊、全谱比成立。
L13k §3 于是给 [L13j](L13j-moving-projection-target.md) (4) 的二维严格余量；
L13j 的后半及 [L08q](L08q-projected-trace-recovery.md) 恢复矩阵权、真实负试探和奇异极限。继续缩小角宽即证 (1)。
取 $p_0(\delta)=2(K_0(L)+1)/(K_0(L)+2)$。

若约束改在原表上，用 $VV^\top=(C_{\rm orig}C_{\rm orig}^\top)^{p-1}$。
在原表余弦为零、原行比在 $[\delta,\delta^{-1}]$ 时新行比仍在此范围；
对每个固定 $p$，紧性给出邻域内的新行比至少为 $\delta/2$（取短比长），
新余弦也可任意小。因此只须用上述阈值中的 $\delta/2$。
两种口径都不推出 $\delta\downarrow0$ 的统一指数窗，也未据此决定一般夹角。
