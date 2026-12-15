# d 正负分组的绝对定标与独立复核

以下用 [主文](README.md) 的高度 \(c_i\)、跳量 \(\Delta_i\)、截值符号 \(\nu\) 和 [固定截面](SECTION.md) 的未缩放七行变量。
上游短文件名均对应 [ebd7f530 的 synthesis](https://github.com/nuodeng33/open-math-lean-studies/tree/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis)。
所有公式取一般实冻结和正则截值。沿用上游对实极点的穷尽，另算每组的 d 符号。

**结论。** 两角度数 \(P(k)=\sum\operatorname{sgn}(d)\nu\) 可以绝对定标。在正无穷端，除一个固定六次式的实根判号和一个二次式外，只用 \(S\) 的几个系数的符号。
给定 k 后，减去 \(K_i>k\) 的三类有限壁跳量的两倍，即得 \(P(k)\)。同一计算也给出按 \(K>k\) 及 d 正负分组的两个**完整**有向数。无需对 \(K=0\) 的高度极点逐个定向。

## 1　公式

沿用 [MORSE-A-15 §§3–5](../MORSE-A-15/README.md) 的 \(B_\sigma(k),\Xi(k)\)。令
\[
 x=S_{14},\qquad y=S_{13},\qquad z=S_{11},\qquad
 j=z-3xy/4,\qquad H=-4j/3,\qquad \epsilon=\operatorname{sgn}j,
\]
\[
 \rho_*={\bf1}_{2x^2-5S_{12}>0},\qquad A=-2[v^9]\sqrt{v^{16}S(1/v)} .
\]
定义下列两个只用 S 的数。

* \(N_\sigma\) 是 a-polar-axis §3 二次式 \(Y_5(c_*)=0\) 中满足 \(\operatorname{sgn} Y_6(c_*)=-\sigma\) 的实根数。该页的 \(c_*\) 是轴形状 \(K^2/u\)，与高度 c 无关。故 \(N_++N_-\) 为 0 或 2。
* 用 \(p=x-4a,\ \beta=y-4b,\ e=X^4+aX^2+bX\)，写 \(B=\operatorname{res} S/e^2\)。在 \(\beta=H/p\) 上取 \(\mathcal D(p)=-B/2\)。对 \(p^3\mathcal D(p)=0\) 的各个非零实根，按 §2 求两数 \(d_0(p),d_{1/4}(p)\)。记
\[
          C_D=\sum_{p}\big(\operatorname{sgn}d_0(p)+\operatorname{sgn}d_{1/4}(p)\big).
\]

则 \(K\to+\infty\) 的极点中，在 \(c\to\sigma\infty\) 端的 \(\operatorname{sgn}(d\mathcal J)\) 之和为
\[
 \boxed{\quad C_\sigma=\sigma(3-\rho_*-N_\sigma)
              -{\bf1}_{\sigma=\epsilon} C_D
              +2{\bf1}_{\sigma=-\epsilon}\operatorname{sgn}A .\quad}       \tag{A1}
\]
从而
\[
 \boxed{\quad P(k)=6-2\rho_*-N_+-N_- -
       \epsilon(C_D+2\operatorname{sgn}A)-2\sum_{K_i>k}\Delta_i .\quad}    \tag{A2}
\]
特别 \(P(+\infty)\) 只读 \(S_{14..5}\)。这里 \(+\infty\) 表示充分大的正则 k 上的常值，大小门槛可以随其余标签变化。

对单个完整目标，记 \(\Xi_d(k)=\Xi_+(k)-\Xi_-(k)\)，即在原 108 点图保持 \(h<0\) 后只和 Hessian 行列式的符号，不再乘 L 的符号。令
\[
 B_{\eta,\sigma}(k)=\frac{B_\sigma(k)+\eta(C_\sigma-\Xi_d(k))}{2},
 \qquad U_\sigma(k;c)=\sum_{\substack{K_i>k\\\sigma(c_i-c)>0}}\Delta_i .
\]
由主文 \(D_{\eta,\sigma}\) 的定义，
\[
 \boxed{\quad
 I_\eta^{>k}(c)=B_{\eta,\sigma}(k)-D_{\eta,\sigma}(k;c)
                          -\sigma\eta U_\sigma(k;c).\quad}               \tag{A3}
\]
\(B_{\eta,\sigma}(k)\) 是整数。两种 \(\sigma\) 任取一种。若需要 \(I_\eta(c)\)，在实闭域中取正无穷小 k 即可，此处没有要求从有限次试算猜测 k 是否充分小。也可把这个截值以下的部分另作计算。

**从极点到公式。** 在一般高度直线的正规曲线上，若 \(K\to+\infty\)，有限实 c 由双有界性排除。每个实极点侧给充分大正则 k 一个实截面点，反之亦然。用局部参数的首项即得
\(\operatorname{sgn}(dr/dK)=\operatorname{sgn}r=\sigma\)。
所以 \(P(+\infty)=C_+-C_-\)。主文 (1) 给 (A2)。

对 (A3)，按主文 (6) 先把上截值放到所有有限极点 K 之外，并超过全部有限 \(K_i\) 及该目标的完整逆 K。在 \(K\to+\infty\) 的组，截值以上的有向数在 c 远端按 (A1) 定标。在 W 组，带 \(\operatorname{sgn}d\) 的单端和为 \(\Xi_d(+\infty)-\Xi_d(k)\)，因为极点中心 \(d=L\)，沿计算曲线 \(L=0\) 的邻域已由 \(h<0\) 排除。倒数 g 组两侧 d 相反而 \(\mathcal J\) 同号，加权和为零。剩下只需
\[
                         \Xi_d(+\infty)=0 .
\]
确实 a-critical-potential §4.1 的两个发散驻点的 Hessian 符号相反。§5 的有限形状给
\(\sum_{\mathcal D'=0}\operatorname{sgn}\mathcal D''=0\)。
这是因为 \(\mathcal D\) 在零和无穷都具有三阶极点，\(\mathcal D'\) 在 \(0^\pm\) 两侧同号，在 \(\pm\infty\) 两侧也同号，把两条半轴的有向越零相加即可。把带权和与 MORSE-A-15 的不带权 \(B_\sigma\) 按两种 d 符号拆分就得到 (A3)。由同一截值的两式相减也可直接复得 (A2)。

## 2　有限四次形状在 K 大端的 d 符号

### 2.1　三十个三阶点

用 a-polar-cubic 的 \(\xi=g/K^3,\ s'=1/K,\ U=u/K,\ V=w/K,\lambda=\ell/K\)。上游在该页用 x 表示这里的 \(\xi\)。七行先将 \(R_3\) 置零，再依次除 \(K^{3,4,4,4,7,7,7}\)，记为 \(F_i\)（从 0 起）。用
\[
         T=3(p\beta-H)/4,\qquad
         d/K=T\lambda-B/2-\beta U-pV-s'R_{15}/2 .
\]
在 \(\mathcal D'=0\) 的三个 \(\xi\) 根上，按该页 §1 的 \(I+J\) 式，\(d/K\to\mathcal D/(8\xi-1)\)，且 \(\operatorname{sgn}\mathcal J=-\operatorname{sgn}(\mathcal D\mathcal D'')\)。对任一固定的 \(\xi\)，带权和由 \(\sum\operatorname{sgn}\mathcal D''=0\) 消掉。

在 \(\mathcal D=0\) 的两点上，\(T=0,\ \xi=0,1/4\)，置
\[
 I=-p\mathcal D'(p)/2,\qquad
 \beta U=-pV=I/(1-2\xi),
\]
\(\lambda\) 由 \(F_1|_{s'=0}=0\) 一次解出，在两点相同。这里 \(d/K\) 零阶为零。只需在这组**固定形状**上读一次系数
\[
 \begin{aligned}
 F_*&=F_4+F_5/2,\qquad (\kappa_0,\kappa_{1/4})=(-8,16),\\
 d_\xi(p)&=-R_{15}/2-\kappa_\xi [s']F_* .                            \tag{A4}
 \end{aligned}
\]
这是 d 本身的极限，右端的 \(R_{15}\) 完全消去。理由是
\(d/K-\kappa_\xi F_*\) 在中心对全部六个形状变量的微分为零。可由 a-polar-cubic §1 的 \(h_4,h_5\) 直接微分，并补回 \(T\) 项。在该页多项式生成器把 \(S_{11}\) 改用 T 后，\(B=B|_{T=0}+3a^2 T\)，而 \(F_*|_{s'=0}\) 的 T 系数为 \((-\lambda+3a^2/2)(\xi^2-\xi+1/8)\)。这也给出所需的 T 导数。故沿真实提升求一阶导数不用求形状的高阶修正。

核验一般非零性时，第一点对 \(S_5\) 的斜率为 \(2I/\beta\ne0\)，第二点给
\[
 d_{1/4}=\frac{-16 I^2}{(p\beta)^2}
 (2S_{12}p\beta-12a^2p\beta-7ap^2\beta+bp^3-8\lambda p\beta-\beta^3).
\]
中心可顺次用 \(F_1,F_2,B\) 的零阶式解 \(S_{10},S_9,S_7\)，因此 \(\lambda\) 是自由参数。上式一般非零。两点均在 \(\epsilon\) 端，\(\operatorname{sgn}\mathcal J=-1\)，合计为 \(-C_D\)。

### 2.2　均衡图与轴

在 a-balanced-zero-index 的坐标 \(t=1/\sqrt K,\ (u,w,\ell)=(X,Y,h)/t^3\) 上，
\[
                 t^3 d=Th-\beta X-pY-tB/2-t^3 R_{15}/2 .
\]

* 在 \(h=0\) 的中心，\(p=\beta=0,\ T=8XY\)。用该页行 \(1,3,4,5,0\) 解 \(G,h,p,\beta,Y\) 的一次项。\(t^3d\) 的一次项对 \(S_7\) 的斜率为 \(-1/9\)，而定 X 的六次式不含 \(S_7\)。这里 \(X'(0)\) 不参与，因为中心对 X 的显式导数为零，固定 \(XY\) 改 X 也不改零阶式。因此 d 阶为 \(-2\)，两侧同号，原有向数两侧相反，故相消。
* 在 \(h\ne0\) 处，写 \(m=p\beta,\ X=pv,\ Y=\beta v\)。零阶 \(Th-2mv\) 与 p 无关且非零。若它为零，\(v=h+1/(4h)\)；代入该页第 3 行，分子与 \(M(h^2)\) 互素。这里未加权的逐点两侧相消不能直接搬用。取 \(t>0\) 计入全部 h 中心，等价于对每个无序位数两侧。对固定 h，所有实 p 根的 \(\operatorname{sgn}\mathcal J\) 之和为零，证明如下。

以 \((X/p,Y/\beta,h,G,m,p)\) 代替 \((X,Y,h,G,b,a)\)，换元行列式 \(16p/m\)。前五行分别除 \(m,p,\beta,m,m\)，总除数 \(m^4\)，在零阶只依赖前五列且主元非零。第 5 行按上游改为
\((D F_5-C(pF_2-\beta F_1))/t\)，此段的 \(D=2G-2h^2-1\) 和 C 用均衡页定义，变换符号与 p 无关。其零阶为 \(z_9 p^{-3} f_6(p)\)，其中 \(z_9\ne0\) 不读 p，\(f_6\) 是该页的六次式。故原六行的行列式符号等于仅依赖固定中心数据的常号乘 \(\operatorname{sgn}f_6'(p)\)，因为换元的 p 与 \(p^{-3}\) 相乘保号。在同一端，\(\operatorname{sgn}\mathcal J=\epsilon\nu\)，\(\nu\) 是六行行列式的负符号。六次式实简单根的导数符号和为零，故加权和仍为零。

在 a-polar-axis §3 的大 u 图上，\(d\sim yK^2/(3c_*)\)。该页的 \(\operatorname{sgn}\mathcal J=\operatorname{sgn}(y c_* Y_6)\) 给每根 \(-\sigma\)，合计 \(-\sigma N_\sigma\)。§4 大 \(\ell\) 图上 \(d/\ell\to-3H/2\)，而 p 与 \(-p\) 两根上 \(\ell\) 同号（该页的 e 对 p 为偶函数，见该页 \(A_0(3H)\) 的定义）。故这两根仍逐端相消。

## 3　发散四次形状

下标 phys 表示物理缩放。用各页的局部参数 \(\rho\)，有
\[
 d_{\rm phys}=\rho^{17}d,\qquad
 d_{\rm phys}=T_{\rm phys}\ell_{\rm phys}
   -K_{\rm phys} B_{\rm phys}/2-\rho^{17} R_{15}/2
   -\beta_{\rm phys} u_{\rm phys}-p_{\rm phys} w_{\rm phys}.
\]
\(\rho^2<0\) 时下面的实判号都在下降后的 t 中作。

**211 和 113。** 这两组贡献合计 \(3\sigma\)。为便于复验，以下字母均用相应上游页内的局部约定。

1. 在 a-joint-211 上设
\[
 C=4U+4V+4L-2Y+2=h+3s+3v .
\]
则 \(d\sim k C/(t^{17}Y^8)\)。由该页
\(t^{29}R_3\to-kf_6/(sY^{14})\)，
\(\operatorname{sgn}\mathcal J=\operatorname{sgn}(f_6 J sY)\)，
故每个正 k 的实中心在 \(\sigma\) 端贡献 \(-\sigma\operatorname{sgn}(C J Y)\)。26 个中心的 \(-\operatorname{sgn}(C J Y)\) 有 16 正 10 负。
2. 在 a-quadratic-113 上用 \(t=1/a_0\)，令
\[
 C=(-3L-U)(y-4b_0)+4W+2y-10b_0 .
\]
此时 \(d\sim k C/t^7\)。该页
\(t^{13}R_3\to-kv/(2U)\)，
\(\operatorname{sgn}\mathcal J=\operatorname{sgn}(v J U)\)，
故每个正 k 的实中心在 \(\sigma\) 端贡献 \(-\sigma\operatorname{sgn}(C J)\)。按该页令 \(y=1\) 即可，因为 C 与 y 成比例，而 J 随 y 的三次幂变化。15 个中心的 \(-\operatorname{sgn}(C J)\) 有 6 正 9 负。

这里两处新量 C 均在实可提升根上严格离零。程序直接复用上游一元表示、实根隔离和有向 Jacobian 计算，另以外向整区间求 C。在第二图先从两行解 W 及 \(b_0\)，每行各自的清分母因子在行内消去。

**两组 25。** 在 a-polar-25 以 \(d_*=L/Z\) 记该页的小 d，以 \(x_*,p_*,1,c_*\) 记核向量，\(s=Z^2\)。令
\[
 C=\big((1-3p_*)d_*-p_*\big)s+2c_*+4x_* .
\]
在两套归一化下
\[
                 \epsilon_{\rm loc}^3 d_{\rm phys}/\rho^5
                            \longrightarrow jC/Z ,
\]
其中 \(\epsilon_{\rm loc}^2=1/K_{\rm phys}\)。确实一次图的 \(B_{\rm phys}\to-4\)，二次图的 \(B_{\rm phys}/\rho^3\to y\)，与该页两种 \(\epsilon_{\rm loc}\) 的常数配合后均给 \(2c_*\) 项。程序在 25 次代数中直接验 C 为单位。于是 d 在两套原参数 \(t=\rho^3,\rho^2\) 中均为九阶极点。每个实中心的两侧 d 异号，\(\mathcal J\) 同号且高度在同一端，故均相消。

**两个十二阶。** 在 a-strict-quartic §2，两图都有
\[
             d_{\rm phys}/\ell_{\rm phys}\sim4\rho^5j/3 .
\]
例如一次图的四项 \(T,-\epsilon_{\rm loc} B/2,-\beta U,-pW\) 除 \(\rho^5j\) 后分别趋于 \(-2,2/3,2/3,2\)，二次图为 \(-2,2/3,2,2/3\)，此处 \(\epsilon_{\rm loc}=K_{\rm phys}/\ell_{\rm phys}\)。因此原始的 \(d/K\) 分别等价于 \(4/t^3,-y/t^3\)。正 K 的侧分别要求 \(\operatorname{sgn} t=\operatorname{sgn}A,-\operatorname{sgn}(Ay)\)，故原始 d 同为 A 的符号。采用 a-index-audit 的更正，两个 \(\mathcal J\) 都为正，共在 \(-\epsilon\) 端给 \(2\operatorname{sgn}A\)。

**最后两组。** a-linear-outer §3 的九阶图中 \(U\to-1/3,\ B_{\rm phys}\to-4\)，故 \(d/K\sim 2/(3t^3)\)。用该页的正根 Z，\(t^9R_3\to-52Z/9\)，所以 d 与高度异号，贡献 \(-\sigma\rho_*\)。a-quadratic-line-ends §1 的两个七阶点有 \(\beta_{\rm phys}=o(\rho^3)\)，\(W/\rho^3\to y/4,\ B_{\rm phys}/\rho^3\to y\)，从而 \(d/K\sim y/(2t^3)\)。实提升时两根 t 同号，仍相消。按 MORSE-A-15 §3 已穷尽 \(K\to+\infty\) 的实端。合计各项即 (A1)。

## 4　大截面上的实际部分逆数

(A2) 之外，还可按同一极点表计**实际**无序部分实点数 \(m_\eta(k)\)，即 \(K=k,\ \eta d>0\) 的点数。固定一般标签，k 充分大时该数也只读 \(S_{14..5}\)。除上述记号外，置

* \(n,n'\) 为 \(\mathcal D,\mathcal D'\) 的实非零根数，\(C'=\sum_{\mathcal D'=0}\operatorname{sgn}\mathcal D\)。
* \(m_B\) 为均衡页 \(h>0\) 两个实 h 上的实 p 根数之和，\(m_{0,\eta}\) 为该页 \(h=0\) 的轴六次式实 X 根中，§2.2 的 \(t^3d\) 一次系数符号为 \(\eta\) 的个数。此时 \(Y=-3H/(32X)\)。
* \(n_L\) 为 a-polar-axis §4 的 \(p^3 J_5\) 实根数，\(A_L=A_0(3H)\) 用 a-shift-zero §2.1 的定义。
* \(n_\Phi\) 为 a-linear-outer §3 二次式 \(\Phi\) 的正根数。

按根式逐项展开即得 \(A_L=A\)。于是
\[
\begin{split}
 m_\eta(k)={}&51+4{\bf1}_{\eta=\operatorname{sgn}A}
       + n+\eta C_D/2+(3n'+\eta C')/2\\
       &+m_B+m_{0,\eta}+(N_++N_-)/2
            +2n_L{\bf1}_{\eta=\operatorname{sgn}A}+n_\Phi .             \tag{A5}
\end{split}
\]
这是逐实侧计数。211、113 及两组 25 的各个实可提升中心都有两侧，d 一正一负，共 \(26+15+10=51\) 对。两个十二阶点和两个七阶点各只用一个正 K 侧，d 同为 A 的符号。在 \(\mathcal D'=0\) 处三个 \(\xi\) 根有两个 \(8\xi-1>0\)，另一个为负。在均衡 \(h\ne0\) 图，取 \(h>0\) 后 t 两侧的 d 异号，避免重复计数。大 u 的两个实轴根 d 异号，大 \(\ell\) 每根的两个实侧 d 同为 \(A_L\) 的符号，因 \(\ell\sim d_* /(e_*^3 s_*^4)\)，上游的 \(d_*=10/3,\ e_*=-11H/A_L\)。九阶图每个正根的两个实侧 d 异号。结合 §1 的逐侧对应即证。配合
\[
                 T_\eta=( (n-4)\epsilon+\eta P(+\infty))/2
\]
还可用 \((m_\eta\pm T_\eta)/2\) 分别得到两种 \(\nu\) 符号的实际数目。

**不依赖任何求根的界。** 均衡页给 \(2\le m_B\le12\)，故两个 d 方向各有至少 53 个无序部分实点，其中与 A 同号的一组至少 57 个。再看总数。若 \(yH>0\)，\(\mathcal D\) 在每条半轴上两端异号，所以 \(n\ge2\)。均衡 \(h=0\) 的六次式首项系数为 y，常数为 \(4(-3H/32)^3\)，也至少两实根。若 \(yH<0\)，同一半轴论证改用于 \(\mathcal D'\)，得 \(n'\ge2\)，且 \(p^3 J_5\) 的首项系数 \(-y/32\)、常数 \(-(3H)^3/8\) 异号，故 \(n_L\ge2\)，与 A 同号的一组此时至少 61 个。于是
\[
   \boxed{\qquad 116+4{\bf1}_{yH<0}\ \le\ m_+(k)+m_-(k)\ \le\ 184 .\qquad}
\]
上界由 (A5) 逐项取次数，\(m_{0,+}+m_{0,-}\le6\)。各点的高度在一般截值上互异，不能把这一数目作为同一完整目标的实逆数。

## 5　零总度开集上的七道必要条件

取 MORSE-A-15 §6 的同一个样本。这里 \(H=7,\epsilon=-1,\rho_*=1,\ A=83/16\)。a-polar-axis 的 \(96yY_5(0)<0\)，故 \(N_\pm=0\)。§2 的六次多项式为
\[
 128p^3\mathcal D(p)=-3p^6+28p^5+154p^4+332p^3+1645p^2-1372 .
\]
四个实根按 p 递增，两列 \(d_0,d_{1/4}\) 的符号对依次为
\((-,-),(-,-),(+,+),(+,+)\)。故 \(C_D=0\)，
\[
               C_+=4,\qquad C_-=-2,\qquad P(+\infty)=6 .
\]
在这一邻域内，充分大的 k 上普通两角总度为零，但两组分别为 \(3,-3\)。此时 \(\mathcal D'\) 在每条半轴各有一个实根，由 \(n=4\) 可知两极值异号。因此 \(C'=0\)，又 \(n_\Phi=1\)，\(n_L\ge2\)，(A5) 给 \(m_+\ge69,\ m_-\ge61\)，合计至少 130 个无序部分逆。对其余低标签的一般取法，任一正则 k 满足 \(P(k)=6-2\sum_{K_i>k}\Delta_i\)。

| k | \(\Xi_+\) | \(\Xi_-\) | \(B_{+,+}\) | \(B_{-,+}\) | \(B_{+,-}\) | \(B_{-,-}\) |
|---:|---:|---:|---:|---:|---:|---:|
|1|4|4|4|0|−2|0|
|2|4|3|4|1|−1|2|
|4|0|2|7|1|3|3|
|8|−1|1|8|2|4|4|
|16|−1|−1|8|4|5|7|
|32|−1|−1|8|4|5|7|
|64|−1|−2|7|4|4|7|

例如在 \(k=16\)，如同一完整目标没有实逆，则高度大于 c 的两组有向数必须恰为
\(8-U_+,4+U_+\)，高度小于 c 的两组有向数必须恰为
\(-5-U_-,-7+U_-\)。从而该截面无序部分实逆数至少为
\[
      \max(12,|4-2U_+|)+\max(12,|-2+2U_-|).
\]
这是必要条件，不假设 \(U_\pm\) 为零，也没有解出样本附近的所有有限壁。各表只用严格非零判号，故可同时取邻域内的一般数据。这里没有把零度当作实际缺口。

## 6　主文的符号、紧性与适用范围

* 按 a-orientation (1) 的 31 个读出，重排行得到 \(\det(\partial_O Y)/(2^{17}q)\)。以 \((\alpha,\beta_0,V)\) 回代
\((u,w,D)=(V\alpha,V\beta_0,2V\alpha\beta_0)\)，正向行列式为 **\(-2uw\)**。再换 V 至 \(\omega\) 才抵消这个负号。故主文 F 至 O 为 \(1/(2uw)\)，Z 至 O 为 \(-1/D\)。用 \(d=qD\) 而非 D 作切口，交换 q 的符号不影响分组。U、W 的局部回代必须分别计 \(-u/J,\ w/J\)。直接得到主文 (3)–(4) 的共同方向。
* 主文 (2) 开部用 \(V=2uw/D\) 恢复原旗，\(\lambda_0=q\lambda,\ \mu_0=h+j\lambda\)。在固定 k 的局部图，实际低读出给 \(A=Ju_{\rm raw}/q,\ B=Jw_{\rm raw}/q\)，由一个非零轴即恢复 J。因此三个有限一般壁的七阶定向不必反演 d。若某一般截值上 \(u=w=0\)，六行额外要求 \(h=0\) 或 \(d=0\)；前者是 W 极点条件，后者已由五个高位主元排除。沿低槽路径做同伦时仍要保留 \(u=w=h=0\) 的可能穿越。
* 在 Q0，\(\det\partial_{Z_Q}Z_F=1/(t A_0)\)，\(A_0\sim-1/t\)。解 \(q=tQ\) 后正 d 侧为 \(bt>0\)，并非只取 \(Q>0,t>0\)。四个根式的 \(R_{9,8,7,5}\) 主元为 \(-v/2\)，加 \(D'^2/(4v)\) 后对 12、15 阶的修正恰为 \(1/(8v),(3B'-y)/(16v)\)，与 a-ten-limits 的行序相同。结合 26 阶行列式的负号，得到 \(-6\)，每中心的小 k 两支恰各给 \(\Delta_i\)，合计 \(-12\)。Q1 的 \(d\to-2Q\delta\) 不变号。
* 紧性有两种不同用途。对有限完整目标，GLOBAL-MF-15 的四高槽下界控制 \(\lambda\)，再用非零轴或 D 控制 J。\(q=0,N_{10}=0\) 的两类低次图允许独立加 \(R_3\)，投影忘 s、c 后可删除。对固定 k 六行，不能引用完整目标紧性，因为 \(R_3\) 可发散。固定截面 §3 的矛盾用的是前六行，有限 a、b 时须用 a-polar-axis §2 代替涉及末行的旧轴估计，单独的 g 极点须排除相应的有限个 k。严格主导时 \(K_{\rm phys}=k\rho^8\) 与 \(R_{15}^{\rm phys}/K_{\rm phys}=\rho^9R_{15}/k\) 同时成立，排除了被援引的各个剩余尺度。这里沿用上游首式及权界，未重算全部消元证书。

**复验。** 需要 Python、python-flint、SymPy 与上述固定提交的 degree32 目录。运行

~~~sh
python -B audit.py /path/to/degree32/synthesis --slices
~~~

不带最后参数时核验 (A1) 新增的一阶式、均衡情形、211、113、25 组、实六次式样本及 \(A_L=A\)。带参数时还复用 MORSE-A-15 的 108 点计算重验表中两列 \(\Xi_\pm\)。表中按 \(\eta\) 求和所得的 \(B_\sigma\) 沿用该页。完整有向数仍需有限壁与截面高度数据，本文未计算任一低位轴的全部实逆，未判定 MF-25，未作 Lean 形式化。
