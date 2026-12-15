# U43：三射线的谱耦合总质量必须严格增加；排除等长两行

**结论。** $2<p<3$，任意有限输出尺寸。沿用 [U04](U04-three-column-curvature.md) 的上界非线性全局极大值设定，$\gamma>1$，有三条标量列外积线性无关。设
$$
 s=p/2,\quad \kappa=1/(s-1),\quad q=\kappa+1,\qquad
 A=(Q/\gamma)^{1/\kappa},\quad B=S^{1/\kappa}.
$$
在相应空间上 $P$ 是首行投影；对 $R=A,B$，$E_x$ 表示其谱投影。则
$$
 \boxed{\quad
 W(A):=\sum_{x>y\ge0}(x^q+y^q)\|E_x P E_y\|_F^2\
 >\ W(B)=\frac{S_{12}^2}{(S_{11}-S_{22})^2+4S_{12}^2}.
 \quad} \tag{1}
$$
然而 $W(A)\le1/4$，所以 **$S_{11}\ne S_{22}$**。特别地，三射线全局严格极值不可能有相等的两行欧氏长度（指块范数表的行）。同一结论适用于 [U07](U07-two-column-curvature.md) 中 $g=0$ 的两列全局严格极值，因为它满足同一对曲率比较。这里只排除指定的极值，不是把任意等行长输入的比较不经论证地归到等行长极值。经典证明，未 Lean。

## 1. 互补指数的严格凹性

对于 $0<c<1$，$0\le z\le1$，定义
$$
 f_c(z)=\frac1c-\sqrt z\,\coth(c\operatorname{atanh}\sqrt z),
 \quad f_c(0)=0,\qquad f_c(1)=1/c-1.
$$
它严格增，且如果 $0<a<1/2,\ b=1-a$，则
$$
 \psi=f_b\circ f_a^{-1}
 \quad\text{在 }[0,1/a-1]\text{ 上严格增、严格凹，且 }\psi(0)=0.
 \tag{2}
$$

先证积分表示。$0\le z<1$ 时
$$
 f_c(z)=\int_1^\infty \frac{z}{t(t-z)}w_c(t)\,dt,\qquad
 w_c(t)=\frac{\sqrt t\,\sin(\pi c)}
 {\pi\big(\cosh(2c\,u)-\cos(\pi c)\big)},\qquad
 u=\operatorname{atanh}(1/\sqrt t).
 \tag{3}
$$
取主值 $\operatorname{atanh} w=\tfrac12\log((1+w)/(1-w))$。在 $z\notin[1,\infty)$ 两种平方根给同一表达式，$\operatorname{atanh}w$ 虚部绝对值小于 $\pi/2$，故 $\coth$ 不出现非零极点，原点也可去。割线 $t>1$ 的上岸取 $\sqrt t$，对应 $\operatorname{atanh}\sqrt{t+\mathrm i0}=u+\mathrm i\pi/2$，从而 $\operatorname{Im} f_c(t+\mathrm i0)=\pi w_c(t)$。函数在 $1$ 附近有界，在无穷远为 $O(|z|^{1/2})$（此时 $\operatorname{atanh}\sqrt z$ 靠近 $\pm\mathrm i\pi/2$）。对 $f_c(z)/z$ 在割平面用 Cauchy 公式，大小圆边界分别由上述界消失，两岸相减得 (3)。这也直接说明 $f_c'(z)=\int_1^\infty w_c(t)/(t-z)^2\,dt>0$，并可在内点继续求导。

对互补的 $a,b$，密度比为
$$
 \frac{w_b(t)}{w_a(t)}
 =\frac{\cosh(2a u)-\cos(\pi a)}{\cosh(2b u)+\cos(\pi a)} .
$$
以 $u^2$ 为变量的两个幂级数系数全正，其逐项比为
$\tan^2(\pi a/2),(a/b)^2,(a/b)^4,\ldots$，严格递减。首个不等式因
$x\mapsto\arctan(x/(1-x))$ 在 $0<x<1/2$ 严格凸（导数为 $1/((1-x)^2+x^2)$），故位于两端弦 $\pi x/2$ 下方。幂级数之比随 $u>0$ 严格减（商求导通分后成对合并），因而随 $t$ 严格增。将 $w_a(t)/(t-z)^2$ 归一为概率密度，$f_b'(z)/f_a'(z)$ 就是这个密度比的均值。对 $z$ 求导等于它与 $2/(t-z)$ 的协方差，严格负；取两份独立样本作差即见。于是 $\psi''<0$ 于内点，延至两端得 (2)。

## 2. 归一化谱对

在 $R=A,B$ 上都满足 $\operatorname{tr}R^q=1$。令 $\mathcal P_R(P)=\sum_x E_x P E_x$，则
$$
 W(R)=\operatorname{tr}R^q\left(\mathcal P_R(P)-\mathcal P_R(P)^2\right)\le1/4 .
 \tag{4}
$$
这是对每个谱子空间展开 $P^2=P$ 后乘以 $x^q$ 求和，故略去的是等谱值内部，而不将任意选基的重谱交叉项计入。$S$ 正定、非对角元正且有简单谱，$B$ 的谱基同 $S$，二阶旋转直接给 (1) 右端。

把权 $(x^q+y^q)\|E_xPE_y\|_F^2$ 放在
$$
 z=\left(\frac{x^q-y^q}{x^q+y^q}\right)^2\in(0,1]
$$
形成有限测度 $\mu_R$。令 $a=1/q,\ b=1/s=1-a$。按 U04 (1)–(2)，
$$
 \mathcal D_q(R)=\int f_a\,d\mu_R,\qquad
 \mathcal D_s(R^\kappa)=\int f_b\,d\mu_R,\qquad
 \mathcal C(R)=\int c(z)\,d\mu_R,
 \qquad
 c(z)=\frac{(1-r)(1-r^\kappa)}{1+r^q},\quad
 r=\left(\frac{1-\sqrt z}{1+\sqrt z}\right)^{1/q}.
$$
例如 $\operatorname{atanh}\sqrt z=(q/2)\log(x/y)$，$f_a$ 中的 $\coth$ 就是 $(x+y)/(x-y)$，$y=0$ 时连续取值。$B$ 侧只有一个内点 $z_0$，质量 $w=W(B)>0$。由 U04，
$$
 \int f_a\,d\mu_A\le w f_a(z_0),\qquad
 \int f_b\,d\mu_A\ge w f_b(z_0),\qquad
 \int c\,d\mu_A>w c(z_0).
 \tag{5}
$$
若 $W(A)\le w$，以零点补足至质量 $w$，不改变三个积分。由 (2) 和 Jensen，
$$
 w f_b(z_0)\le\int f_b\,d\mu_A
 \le w\psi\!\left(w^{-1}\int f_a\,d\mu_A\right)\le w f_b(z_0).
$$
严格凹和严格增要求补足后的全部质量都在 $z_0$，与第三式矛盾。这证明 (1)。

## 3. 定量余量

写 $h=c\circ f_a^{-1}$、$t_0=f_a(z_0)$。取有限非负常数
$$
 K=\max\left(0,\sup_{\substack{0\le t\le q-1\\t\ne t_0}}
 \frac{h(t)-h(t_0)-h'(t_0)(t-t_0)}
 {\psi(t_0)+\psi'(t_0)(t-t_0)-\psi(t)}\right).
$$
有限性来自 (2)、$\psi''(t_0)<0$ 和内点光滑；当固定 $q$ 且 $z_0$ 留在 $(0,1)$ 的紧子集时可一致取界。因 $h'(t_0)>0$，将上述点态界积分并用 (5)，有
$$
 \begin{aligned}
 0<\mathcal C(A)-\mathcal C(B)
 &\le \big[h(t_0)-t_0 h'(t_0)+K(\psi(t_0)-t_0\psi'(t_0))\big]\,(W(A)-w)\\
 &\le C_{q,z_0}\,\frac{(S_{11}-S_{22})^2}{4((S_{11}-S_{22})^2+4S_{12}^2)},
 \end{aligned}
$$
其中 $C_{q,z_0}$ 可取方括号的绝对值，末步用 (4)。[U05](U05-cross-gap.md) (2) 再给
$1-\gamma^{-1}<2(\det S)(\mathcal C(A)-\mathcal C(B))/S_{12}^2$。所以在交叉量和标量谱比不退化时，任何剩余三射线的严格违例至多为两行平方长度差的二阶量；没有由此排尽不等行长的情况。
