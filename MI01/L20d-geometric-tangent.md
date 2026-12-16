# L20d：长行极小谱的公共倒变量，互补极点在几何中点以上

采用 [L20c](L20c-complementary-paired-window.md) §1 的真实下界、$d=2/q\in[1/3,1/2]$、$n=2-d,\ h=1-d,\ r=t^2,\ M=w+(1-w)t^{2n},\ J=M^{1/n}=j^2$ 及 $Z$。若
$$
           0<t\le7/320,\qquad 0<w\le1/2,\qquad J\ge t,
$$
则 $\mathcal W_{q/2}(W)\ge\mathcal W_{q/2}(H)$。特别若还满足平衡权 $w\ge t^2/(1+t^2)$，则由 L20a §3、L19 不能有三条独立的标量列外积。第一项不需要附加的平衡权假设。只证所列参数的最坏点，另侧 $J<t$、非平衡权的三分幂、两列均另议。经典推导及[带误差外包的数值证书](check_l20d.cpp)，未 Lean。

## 1. 参数和两侧相同的四次多项式

短行按 [L20a](L20a-half-power-row-shifts.md) 用 $13/20$，长行需出移位
$b=20[r+w(1-w)(1-r)^2]/13$ 的非负证书，或消掉三阶差商。为免混淆以下用 $W_b$ 表示放缩后的移位，不表示原矩阵。设
$$
 s=t/J,\quad a=t/j=sj,\quad P=s^{2h},\quad C=a^{2d},\quad
 B=a^{2n}=Ps^2M,\quad r=MPC,\quad W_b=b/M,\quad \gamma=r/b .
$$
有 $0<s\le1,\ 0<j<.82$，后者因 $M\le[1+(7/320)^3]/2<.82^{10/3}$。直接解 $w=M(1-B)/(1-MB)$ 得
$$
 W_b=\frac{20}{13}\left[PC+(1-B)(1-M)\frac{(1-r)^2}{(1-MB)^2}\right],
 \qquad \gamma=PC/W_b.
$$

在 L20c (1) 定义的多项式中，记 $U=U(j),\ U_0=U(a)$。对 $y=j$、$a$ 各自用 $A,B_*$ 如该稿，记
$$
 \begin{split}
 \mu&=AB_*,\qquad \nu=A+B_*-2\mu(1+y^2),\qquad
 \pi_y=2\mu y^2-C_- y A[1-B_*(1+y^2)],\\
 Q_y&=(\mu y^4,\ \nu y^2,\ \pi_y,\ \nu,\ \mu),\\
 R_y&=(-(1+U_y)Q_0,\ -(1+U_y)(2Q_0+Q_1),\
        (2U_y-1)\mu+U_y(2\nu+\pi_y),\ U_y(\nu+2\mu),\ U_y\mu).
 \end{split}                                                       \tag{1}
$$
向量按低次在先排列，$Q_i$ 在此表示 $[z^i]Q_y$，$U_y=U(y)>0$。正性和 $\mu,\nu,\pi_y\ge0$ 来自 L20c 的两个因子（$2U_y=(1-y^2)(A+B_*)$）。$(1-z)^2 R_y=z^2-(1+U_y-U_y z^2)Q_y$，故 (1) 与该稿相同。下文不带参的 $R,Q,\mu,\nu,\pi_j$ 取 $y=j$。

记
$$
 \begin{array}{ll}
 f_1=(1-M)(1-C),\quad F=C+f_1,\quad T=dC+(1+U_0)f_1,
 & Z(r)=rPF,\quad Z'(r)=PT,\\
 E=(1-B)(1-j^{2d}),\quad f=B+E,\quad p_1=dB+(1-U)E,
 & Z(1)=f,\quad Z'(1)=p_1,\\
 g=(f-rPF)/(1-r),\quad K=(g-p_1)/(1-r),&
 q_0=(2g-PT-p_1)/(1-r)^2 .
 \end{array}
$$
$q_0$ 是 $Z$ 的配对差商，非指数。由 L20c (1)，低段用 $y=t/z$（$z=\sqrt x$）和高段用 $z$ 时，相应的余项下界分别为
$$
 P\,\frac{N(y)}{Q_a(y)},\quad N=f_1R_a-h C Q_a;
 \qquad
 E z^2 R(z)/Q(z)-EU(1+z)^2-hB .                                    \tag{2}
$$

## 2. 非负差商：一个分割量及两张无奇异系数表

取 $q_0\ge0$，直接用 $Z$。令
$$
 \begin{aligned}
 \Omega&=T-F+MCK+Cq_0[b(r-2)-1]/W_b,\\
 \beta&=n s^2 M-T+2MC\left[\frac{f-PF}{1-r}+(1-r/2)q_0\right]
                       +(2+\gamma)Cq_0/W_b .
 \end{aligned}
$$
由 $g-f=r(f-PF)/(1-r)$ 及 $f-p_1=EU+hB$ 得
$$
 K-\gamma(r+b)q_0-EU-hB=rP\Omega,\qquad
     (1+\gamma)^2 q_0-E(1+U)=P\beta .                              \tag{3}
$$
验 $K,\Omega\ge0$。置 $c=a^d,\ H_*=\sqrt{PM}=t/c$，在有限正有理数表中选 $\lambda$，以 $y\ge\lambda c$（低）、$X=z/H_*\ge1/\lambda$（高）分割，恰好相接。

**低段。** 令 $T_*=q_0[1+b(2-r)]$。由 [R12 (3)](R12-long-row-compact.md) 及 (2)，只需
$$
         W_b y^2 N(y)-C T_*(1+y)^2Q_a(y)\ge0 .                     \tag{4}
$$
确实这先给 $N\ge0$，故在 $(x+b)$ 所乘的余项上只保留 $b$，又可舍非负的 $K$ 项和 $q_0$ 余下的正 $x$ 项。为验 (4)，其第 $i$ 项系数先除以 $c^{\max(4-i,0)}$，用 $a^2/c=a^n$。在 $y\mapsto y+\lambda c$ 的三角形 Horner 更新中，从 $i+1$ 传到 $i$ 的乘数在 $i<4$ 取 $\lambda$，否则取 $\lambda c$；平移后仍按同幂缩放。若 $W_b(T-F)\ge CT_*$，五、六次项可先删去：六次系数是该差乘 $\mu_a$，五次系数是该差乘 $\nu_a+2\mu_a$ 再加 $2W_b h C\mu_a$。程序验平移后各项非负。

**高段。** 将 R12 (3) 高段右边乘 $Q$，用 (2)、(3)，精确得到
$$
 \begin{split}
 &E(z^2+b)z^2R(z)+hB(z^2+b)z(2+z)Q(z)\\
 &\quad+(1+z)^2Q(z)\left[(z^2+b)rP\Omega+z^2 b(1+\gamma)^2 q_0\right].
 \end{split}
$$
舍去 $hB,\Omega$ 两项，除 $b z^2 H_*^2$。目标为
$$
 \mathcal H(X)=
 \frac{ E(1+PX^2/W_b)R(H_*X)+(1+\gamma)^2q_0(1+H_*X)^2Q(H_*X)}
      {H_*^2}\ge0.                                                \tag{5}
$$
令 $\mathcal A=[R+(1+U)(1+z)^2Q]/z^2$，由 (1) 这是多项式。故 (5) 另一式为
$$
 E X^2\left[\mathcal A(H_*X)+\frac{R(H_*X)}{MW_b}\right]
   +\beta (1+H_*X)^2\frac{Q(H_*X)}M .
$$
后式不含负幂：$j^4/M=j^{2d},\ j^2H_*/M=j^d\sqrt P,\ H_*^2/M=P$。代码只取 $X^0,\dots,X^4$，因为原 (5) 的五、六次系数均非负。若三、四次项更多放缩，用 $\mathcal H_3=\sqrt P\, h_3,\ \mathcal H_4=P h_4$，其中
$$
 \begin{aligned}
 h_3&=j^n[E R_3+(1+\gamma)^2q_0(\nu+2\pi_j+Q_1)]
       -E(1+U)(\nu+2\mu J)j^d/W_b,\\
 h_4&=M[E R_4+(1+\gamma)^2q_0(\mu+2\nu+\pi_j)]+E R_2/W_b .
 \end{aligned}
$$
$h_4>0$ 且 $h_3\ge0$ 时两项可删；$h_4>0$ 但 $h_3$ 的计算下界 $\underline h_3<0$ 时，可配方在二次系数扣除 $\underline h_3^2/(4h_4)$ 后删。否则直接保留。对剩余多项式验 $X\ge 1/\lambda$ 非负。

## 3. 非正差商：用原行的正幂消除

取 $q_0\le0$。如 [R12a §3](R12a-long-row-geometric.md)，行压缩的原行幂势给可用变分 $f_-(x)=x^n$；这是 $\|P W^{q-1}P\|_{2/n}$ 的对角 Jensen 在 $PYP$ 谱基上作用于 $m_n^{2/n}$，变分可去掉正因子。其 $p_r>rp_1$ 且
$$
 g_-=(1-r^n)/(1-r),\quad q_-=(2g_- -n-nr^h)/(1-r)^2>0
$$
（导数严格凹）。令 $\eta=-q_0/q_-$，$K_d=K+\eta(g_- -n)/(1-r)$，取 $Z+\eta f_-$，差商恰为零。验 $K_d,\ T-F,\ EU-\eta h$ 均严格正。因此
$$
       K_d-EU-hB+\eta h=r[P(T-F)+\eta h r^h+rK_d]\ge0 .
$$
此式直接将零差商代入 (3) 的首式一般版 $K_f-f(1)+p_1=r[p_r-f(r)/r+rK_f]$。

低段幂函数的凸余项可舍。高段，由 $z^{2h}\ge1+2h(z-1)$，
$$
        \frac{z^{2n}-1-n(z^2-1)}{(z-1)^2}
                 \ge h(1+z)^2-h z^2 .
$$
故由 R12 (3) 只须
$$
              N(y)\ge0\ (y\ge a\lambda),\qquad
     E R(z)-\eta h Q(z)\ge0\ (z\ge j/\lambda).                      \tag{6}
$$
两段切口仍相接。低段代 $y=aX$ 除 $a^2$；高段代 $z=jX$ 除 $j^2$。由 (1) 无负幂，四次项非负可删，三次项也可删，因 $T-F=U_0 f_1-hC>0$、$EU-\eta h>0$。验余项在各自的区间非负。$q_0=0$ 两节均允。

## 4. 重放

将 [check_l20d.cpp](check_l20d.cpp) 与 [check_r12.cpp](check_r12.cpp) 同目录，按首行以 IEEE-754 binary64 最近舍入、C++17、断言开启、禁用 fast-math 及乘加融合编译。沿用 R12 §4 及 [π 澄清](R12-erratum.md)，触零的正幂上界与下界按 R12a §4 端点法；只以闭盒外包正参数，未令真实谱点为零。三轴取 $j=.82 x_1,\ s=x_2^4,\ d=(2+x_3)/6$。只按 $t>7/320$ 及差商不可能的符号剪枝；在正段的配方步骤是否启用只影响效率。证书 D0 为 §2，5231 叶、深度 18；D1 为 §3，404 叶、深度 16。这里的分段不使用无有效阈值的小谱定理。
