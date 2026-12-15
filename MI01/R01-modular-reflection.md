# R01：模群反射的亲和估计；显式排除一片三射线极值

**范围。** 只考虑 [U43](U43-mass-curvature.md) 的上界三条独立标量射线严格全局极大值，以及该文含入的 [U07](U07-two-column-curvature.md) 两列 \(g=0\) 极值，\(2<p<3\)。沿用 \(A,B,P,q\)，令
\[
 \rho=A^q,\quad \sigma=B^q,\quad
 h=\tfrac12\log(\sigma_+/\sigma_-)>0,\quad
 c=\frac{|B_{11}-B_{22}|}{\lambda_+(B)-\lambda_-(B)}<1.
\]
按标量两行的长度降序编号。**这些严格极值不能同时满足**
\[
 \boxed{\qquad 0<h\le\frac{\pi}{4\sqrt2},\qquad c\le\tanh(h/2).\qquad} \tag{1}
\]
即这里两个阈值均显式且不依赖维数、列数或指数。若直接用 \(S=C_p(T)C_p(T)^T\) 读取，则 \(h=(p/4)\log(\lambda_+(S)/\lambda_-(S))\)，\(c=(S_{11}-S_{22})/(\lambda_+(S)-\lambda_-(S))\)。这不是给定窗口内**任意输入**都已经解决的断言。经典证明，未 Lean。

## 1. 反交换给出的全局约束

在任意有限维上，设 \(\rho\succeq0,\ \operatorname{tr}\rho=1\)，\(J=J^*=J^{-1}\)，\(U\) 酉且与 \(\rho\) 交换。设
\[
 D=(J+UJU^*)/2,\quad E=(J-UJU^*)/2,\quad
 m=\operatorname{tr}\rho J,\qquad w=\operatorname{tr}\rho E^2.
\]
对一切 \(0\le v\le1/2\)，有
\[
 \boxed{\quad m+v\,\operatorname{tr}\sqrt\rho E\sqrt\rho E
       \ \le\ R_v(w):=\sqrt{1-w+v^2 w^2}.\quad} \tag{2}
\]
事实上 \(D^2+E^2=I,\ DE=-ED,\ \operatorname{tr}\rho D=m\)。可选正交基，\(D\) 对角，\(E\) 以模长 \(a_i=\sqrt{1-d_i^2}\) 把第 \(i\) 个基向量映至第 \(i'\) 个，\(i\mapsto i'\) 为对合。对 \(0<|d_i|<1\)，这是因为 \(E/a_i\) 将正负等幅的两个谱空间酉互换；在 \(d_i=0\) 内将 \(E\) 对角化；\(|d_i|=1\) 时 \(E=0\) 取不动点。

置 \(T=\sqrt\rho,\ t_i=\rho_{ii}\)，按 \(a_i a_j\le(a_i^2+a_j^2)/2\)、交换 \(i,j\) 及逐行 Cauchy，
\[
 \operatorname{tr}TETE
 \le\sum_{i,j}a_i a_j |T_{ij}||T_{i'j'}|
 \le\sum_i a_i^2\sqrt{t_i t_{i'}} .
\]
每个非平凡二元组权为 \(t_i+t_{i'}\)，归一后对左侧的贡献至多
\(d_i x+v a_i^2\sqrt{1-x^2}\le R_v(a_i^2)\)，其中
\(x=(t_i-t_{i'})/(t_i+t_{i'})\)；零权略去。不动点同样成立。由 \(4v^2\le1\)，\(R_v\) 在 \([0,1]\) 凹，再用一次 Jensen 即得 (2)。无需 \(\rho\) 可逆。

## 2. 在两点标量谱处取切线

记 \(b=\tanh h,\ e=\operatorname{sech}h,\ z_0=b^2,\ w_0=1-c^2\)。由 U04 行质量关系，\(J=2P-I\) 满足 \(m=cb\)。\(c=0\) 已被 U43 排除。设 \(c>0\)，取
\[
 v=\frac{ce}{b(1-c^2)},\qquad d=\frac{c^2}{b^2(1-c^2)}.
\]
于是 \(c\le\tanh(h/2)\) 正好保证 \(v\le1/2\)。

以下在 \(\rho\) 的谱基记 \(t_i\) 为谱值，\(\langle L\rangle=\sum_{ij} t_i|J_{ij}|^2 L_{ij}\) 为概率平均。取 \(U=\rho^{\,\mathrm i\pi/(2h)}\) 于正谱，零谱上任意统一酉相位。正谱对令
\[
 \xi=\tfrac12|\log(t_i/t_j)|,\quad
 z=\tanh^2\xi,\quad S_\xi=\sin^2(\pi\xi/(2h)).
\]
恰一端零时 \(\xi=\infty,\ z=1\)，以两相位差一半的正弦平方定义 \(S_\xi\in[0,1]\)，并取 \(\operatorname{sech}\xi=0\)；双零忽略。于是
\(w=\langle S_\xi\rangle,\ \operatorname{tr}\sqrt\rho E\sqrt\rho E
=\langle S_\xi\operatorname{sech}\xi\rangle\)，后式按 \(i,j\) 对称合并可见。

\(R_v(w_0)=c/b=m+v w_0e,\ ve-R_v'(w_0)=b/(2c)\)。在 (2) 右侧用 \(w_0\) 的切线作上界，得到
\[
 \boxed{\quad
 \big\langle S_\xi[1+2ed(\operatorname{sech}\xi-e)]\big\rangle\le w_0 .
 \quad} \tag{3}
\]

## 3. 互补 Stieltjes 核的二次切函数

记 [U43](U43-mass-curvature.md) 的 \(F=f_{1/q},\ G=f_{1-1/q}\)，下标 \(0\) 表示取 \(z=z_0\)。定义
\[
 \lambda=\frac{G'_0+dG_0}{F'_0+dF_0},\qquad
 H(z)=G(z)-\lambda F(z),\qquad y=z/z_0.
\]
有 \(\lambda>0,\ H_0>0\)，因为 \(G\circ F^{-1}\) 严格凹、过原点且内点二阶导负。对 \(0\le z\le1\)，
\[
 \frac{H(z)}{H_0}\ \le\ y(2-y)+d z_0y(1-y), \tag{4}
\]
且 \(z\notin\{0,z_0\}\) 时严格。

证明：由 U43 (3)，\(F,G\) 是 \(k_u(z)=z/[u(u-z)]\) 在 \(u>1\) 的正混合，且 \(G\) 的密度与 \(F\) 的密度之比严格递增。展开
\[
 \frac{H(z)}{H_0}
 =\frac{G(z)(F'_0+dF_0)-F(z)(G'_0+dG_0)}{G_0F'_0-F_0G'_0}
\]
为双积分，配对 \(u>v'>1\) 与交换项。分母各组权严格正：密度行列式为正，且
\(k_u(z_0)k_{v'}'(z_0)-k_{v'}(z_0)k_u'(z_0)>0\)，因为 \(k_u'/k_u=1/z+1/(u-z)\)。故原比为逐组比值的概率平均。各积分在 \(z=1\) 也收敛，由 U43 表示或单调收敛。令
\[
 \Delta=z_0-z,\quad L=1/z_0+d,\quad
 A_1=(u-z_0)^{-1}+(v'-z_0)^{-1},\quad B_1=((u-z_0)(v'-z_0))^{-1}.
\]
逐组比值为
\(y[1+(L+A_1)\Delta]/(1+A_1\Delta+B_1\Delta^2)\)：
分子通分后是 \(z\) 乘一次式，归一值与导数分别是 \(1,-d\)，已唯一确定。它不超过 \(y(1+L\Delta)\)，即 (4)；通分之差分子为
\(y\Delta^2[L(A_1+B_1\Delta)+B_1]\)，括号严格正，因 \(u+v'-z_0-z>0\)。

## 4. 三角函数与双曲函数的比较

先证 \(S_\xi\ge y(2-y)\)。若 \(0\le\xi\le2h\)，设 \(k=\pi/(4h)\ge\sqrt2\)，则
\[
 \frac{\tan(k\xi)}{k\xi}\ge\frac{\sinh(2\xi)}{2\xi}\quad(0<\xi<2h).
\]
确切地，\(\tan x/x=\sum A_n x^{2n}\) 满足 \(A_0=1,\ A_1=1/3,\ (2n+1)A_n=\sum_{j=0}^{n-1}A_j A_{n-1-j}\)，故 \(A_n\ge 2^n/(2n+1)!\)，逐项比较即可。因此 \(\tanh\xi/\sin(k\xi)\) 非减（取对数导数），在 \(\xi=h\) 两边分别给
\(y\le 2\sin^2(k\xi)\) 与 \(y\ge 2\sin^2(k\xi)\)。因为右侧为 \(1-\cos(2k\xi)\)，可得 \((1-y)^2\ge\cos^2(2k\xi)\)。在 \(\xi=2h\) 已有 \(y\ge2\)，以后的结论平凡，含零谱对。

最后 \(1+2ed(\operatorname{sech}\xi-e)>0\)：由 (1) 得 \(2ed\le 1/(1+e)\)。将 \(S_\xi\) 换成其下界后，与 (4) 右端之差正好是
\[
 \frac{dy(z_0-z)^2}{\operatorname{sech}\xi+e}
 \left(\frac{2e}{z_0}-\frac{1}{\operatorname{sech}\xi+e}\right)\ge0,
\]
因 \(h\le\pi/(4\sqrt2)\) 保证 \(2e^2\ge z_0\)。故 (3) 给出 \(\langle H\rangle\le w_0 H_0\)。反之 U43 (5) 乘四，因 \(J=2P-I\) 且等谱时 \(F=G=0\)，正好给 \(\langle H\rangle\ge w_0 H_0\)。由 (4) 取等必有谱对仅落在 \(0,z_0\)。于是 \(F,G\) 两式迫使 \(z_0\) 上的质量为 \(w_0\)，违背 U43 (5) 的第三个严格交叉量不等式。证毕。

**边界。** (2)–(4) 各自的适用域比 (1) 大；不能省去 \(v\le1/2\) 而继续声称 \(R_v\) 凹，也不能把上述正弦比较外推到任意 \(h\)。
