# U15：排除上界四个二阶块的奇异总矩阵极值

**结论。** 在 [U14](U14-singular-corner-quartic.md) 的条件下，奇异总矩阵 $T$ 不可能存在。换言之，$2<p<3$、上界严格违例的全局极值若只有两正混合列、真实行维为 $2$、四格为可逆二阶块，则总矩阵必可逆。结合 [U13](U13-repeated-cross-ratio.md)，正交叉比的两个谱值互异且都不等于 $1$。

这是经典极值排除，不是对任意给定奇异表直接证明范数比较；尤其没有排除可逆总矩阵、三列或更大支持的严格极值。未 Lean。

**证明概要。** 奇异性使总 Euler 算子在有效三维空间里是对角阵加秩一，局部 Euler 也有共享此方向的形式。用三个正谱点对逆幂作二次插值；在行对角块上，这个支撑投影的两个对角元不相等，迫两类局部割线出现特定符号。U14 情形 I 立即矛盾。情形 II 再由三谱交叉插值和一个纯标量差商估计得矛盾。

## 1. 共享的秩一表示

反设 $T$ 奇异。沿用 U14 的实三角规范及记号，以下 $l_i=L_i/L>0$、$l_1^2+l_2^2=1$。按递增顺序，$\Theta_L$ 的三个正谱值为
$$
0<x<y<z,\qquad \kappa=2/(p-2)>2 .
$$
为避免与谱值 $z$ 冲突，本篇把 $b-d$ 记为 $z_0$。U14 两类都没有零的 $m_i,n_j$；统一定义 $s_i=k_i/m_i,\ t_j=h_j/n_j$。在情形 I，$J_i,H_j$ 与 $m_i,n_j$ 分别同号；在情形 II，由 U14 (9) 和严格根位，$s_i,t_j$ 严格大于 $Z$。因此两类都有
$$
s_i>Z,\quad t_j>Z,\quad J_i=m_i(s_i-Z),\quad H_j=n_j(t_j-Z).
\tag{1}
$$

在 U14 §3 的有效三维空间中，以 $e_0$ 表示共同第一轴，$e_i$ 表示第 $i$ 行的第二轴。原第 $i$ 行的第一轴向此空间正交投影为 $l_i e_0$。仍以 $\Theta$ 表示 $\Theta_L$ 在此空间的限制。则
$$
\Theta=\operatorname{diag}(Z,s_1,s_2)+\rho\,v v^T,\qquad
v=(1,-l_1/m_1,-l_2/m_2)^T,\qquad
\rho=\Theta_{12}m_1m_2/(l_1l_2).
\tag{2}
$$
这里 $\Theta_{12}=e_1^T\Theta e_2>0$：由 $P_1^T(\Theta_L)_{12}P_2=kI$ 的第二对角元得到。该合同的非对角元给
$l_1\Theta_{02}+m_1\Theta_{12}=l_2\Theta_{01}+m_2\Theta_{12}=0$。所以 (2) 的三个非对角元已对。又由 U14 (3) 对总表第一列方向应用 $\Theta_L T=G$，
$$
\Theta (1,l_1m_1,l_2m_2)^T=(Z,l_1k_1,l_2k_2)^T.
$$
左边输入向量和 $v$ 正交，且三个坐标均非零，故 (2) 的对角元也对。

局部记 $E_{ij}=E^L_{ij}$，由 $E_{ij}(1,m_i)^T=(Z,k_i)^T$ 和实对称性，
$$
E_{ij}=\operatorname{diag}(Z,s_i)+\rho_{ij}\,v_i v_i^T,\qquad
v_i=(1,-1/m_i)^T,\qquad \rho_{ij}=-m_i H_j/d_{ij}.
\tag{3}
$$
最后一式由 $E_{ij}=G_{ij}T_{ij}^{-1}$ 的上右元 $H_j/d_{ij}$ 得到。固定每行，写下标 $D$ 表对角格、$O$ 表非对角格。由 U14 (1)、(5) 及两类符号，
$$
\rho_O>\rho_D,\qquad \rho_O>0,\qquad
\rho_D<0\text{（情形 I）},\qquad \rho_D>0\text{（情形 II）}.
\tag{4}
$$

## 2. 逆幂插值强制割线符号

令 $P(t)=a_0(t^2-\eta t+\zeta)$ 为 $t^{-\kappa}$ 在 $x,y,z$ 的二次插值多项式，$a_0>0$ 由严格凸性可知。置 $F(t)=t^\kappa P(t)$，$F(0)=0$。则 $F(\Theta_L)$ 是总左支撑正交投影。以 $M=\gamma^{-(\kappa+1)}>0,\ Q=TT^T$，有 $Q=\Theta_L^\kappa/M$。局部有 $T_{ij}T_{ij}^T=c_{ij}^2g_{ij}^{-\kappa}E_{ij}^\kappa$。分别对 $Q,\ GT^T,\ GG^T$ 取第 $i$ 个行对角块，再作 $P$ 的线性组合，得
$$
\begin{pmatrix}l_i^2&0\\0&1\end{pmatrix}
=\sum_j w_{ij} F(E_{ij}),\qquad w_{ij}=M c_{ij}^2g_{ij}^{-\kappa}>0.
\tag{5}
$$
此投影不等于二阶单位阵；第一对角元严格小于一是这里的关键。

写 $F(E_{ij})=\chi_{ij}E_{ij}+b_{ij}I$，其中
$\chi_{ij}=(F(\alpha_{ij})-F(\beta_{ij}))/(\alpha_{ij}-\beta_{ij})$。由 (3)、(5) 的非对角元与对角差，
$$
\sum_j w_{ij}\rho_{ij}\chi_{ij}=0,\qquad
(s_i-Z)\sum_j w_{ij}\chi_{ij}=1-l_i^2>0 .
$$
由于 $\rho_O>\rho_D$，解这个二元系统得到
$$
\chi_D>0\quad\text{两类都成立},\qquad
\chi_O<0\quad\text{情形 II}.
\tag{6}
$$
另一方面，$t^{-\kappa}$ 的三阶导数严格负，故对 $t>0$，$F(t)-1$ 与 $(t-x)(t-y)(t-z)$ 同号（插值余项）。情形 I 由 U14 删去第二根，
$$
x<\beta_D<y<\alpha_D<z.
$$
所以 $F(\beta_D)>1>F(\alpha_D)$，与 (6) 冲突。今后只考虑情形 II，有 $m_1,m_2>0,\ n_1,n_2<0$，且
$$
\beta_O<y<z<\alpha_O.
\tag{7}
$$

## 3. 总二阶差商比严格小于两非对角格的局部比

用 $[x,y,z]f$ 表示二阶差商，定义
$$
D_r=[x,y,z]\,t^r,\qquad h=D_{\kappa+1}/D_\kappa,\qquad
j=D_{\kappa+2}/D_\kappa,\qquad \varepsilon=h^2-j .
$$
要证
$$
h<\frac{bc-ad}{b+c-a-d}<\min(b,c).
\tag{8}
$$
第二个不等式只需 U14 的 $u=b-a,v_0=c-d,w=c-a,z_0=b-d$ 全正；这里 $v_0$ 为标量。为证第一个，记
$$
\mathcal A=P_1^TQ_{12}P_2,\qquad
\mathcal B=P_1^T(GT^T)_{12}P_2 .
$$
下标 $12$ 在大写四阶矩阵上指原表二阶交叉块，在 $\mathcal A,\mathcal B$ 上指二阶矩阵的上右元。对 $Q,GT^T$ 限于有效三维时，它们分别是 $\Theta^\kappa/M,\Theta^{\kappa+1}/M$。二次插值时常数项在原四维空间须乘支撑投影 $\Pi$。$P_1^T\Pi_{12}P_2$ 与 $P_1^T(\Theta_L)_{12}P_2$ 都对角（前者只可能第一对角元非零）。因此
$$
\mathcal B_{12}=h\mathcal A_{12},\qquad
\mathcal A_{12}=\frac{D_\kappa}{M} L_1 L_2\xi_2
 (l_1 e_0+m_1e_1)^T\Theta^2 e_2>0 .
\tag{9}
$$
最后的内积由 (2) 等于 $\rho l_1l_2(s_1-Z)/m_2$：向量 $l_1e_0+m_1e_1$ 与 $v$ 正交，先作用一次 $\Theta$ 即得。情形 II 中 $\rho>0$，且 $D_\kappa>0$。

核对另一种展开。以 $M_i=P_i^TP_i,\ N_j=U_j^TU_j,\ \mu_i=\det P_i,\ \nu_j=\det U_j$，令
$$
B_1=M_1 N_1 M_2,\quad B_2=M_1\Delta N_2 M_2,\quad
E_*=\mu_1(A\nu_1 I+B\nu_2\operatorname{adj}\Delta),\quad
H_*=\mu_2(C_0\nu_1 I+D\nu_2\Delta).
$$
则 $\mathcal A=B_1+B_2$。由 $G_{ij}=\ell_{ij}T_{ij}-\tau_{ij}T_{ij}^\sharp$ 和 $GT^T=TG^T$，
$$
\mathcal B=a B_1+b B_2-E_*M_2=c B_1+d B_2-M_1 H_* .
$$
取上右元，前式乘 $v_0$、后式乘 $u$ 后相加。用 U10 的 $u m_1=A n_1-B n_2,\ v_0m_2=-C_0 n_1+D n_2$，得
$$
\begin{aligned}
\left(h-\frac{bc-ad}{u+v_0}\right)\mathcal A_{12}
&=-\frac{\mu_1\mu_2}{u+v_0}
\big[v_0(A\nu_1+\lambda B\nu_2)m_2
 +u(C_0\nu_1+\lambda D\nu_2)m_1\big]\\
&=-\frac{\mu_1\mu_2}{u+v_0}(AD-BC_0)(\nu_1 n_2+\lambda\nu_2 n_1)<0.
\end{aligned}
$$
因为 U14 (4) 给 $AD<BC_0$，且 $n_1,n_2<0$。结合 (9) 得 (8)。

## 4. 三个正节点的纯标量估计

本节只用 $0<x<y<z,\ \kappa>2$，及第 2、3 节定义的 $\eta,h,j,\varepsilon$。对 $r>0,\ b>a>0$ 记
$$
L_r(b,a)=\frac{b^{r+1}-a^{r+1}}{b^r-a^r},\qquad
T_r(b,a)=\frac{(b-a)(ab)^{r/2}}{b^r-a^r}.
$$
证明
$$
2h>\eta,\qquad \varepsilon\ge T_{\kappa-1}(z,y)^2,\qquad
T_{\kappa-1}(z,y)>T_\kappa(\alpha,\beta)\quad
(0<\beta\le y<z\le\alpha).
\tag{10}
$$

### 4.1 两个差商的比较

前两式齐次，缩放到 $y=1$。只在本节子段记
$$
A_*=\frac{z^\kappa-1}{z-1},\quad B_*=\frac{1-x^\kappa}{1-x},\quad
D_*=\frac{A_*-B_*}{z-x}>0,\qquad r=\kappa-1>1.
$$
由差商递推，
$$
h=z+v,\quad v=B_*/D_*,\qquad
\varepsilon=(h-z)(h-L_\kappa(1,x))=v(z-1+v-x^\kappa/B_*).
\tag{11}
$$
确实 $j-zh=[x,1]\,t^{\kappa+1}/D_*=(h-z)L_\kappa(1,x)$。
定义
$$
v_*=\frac{z-1}{z^r-1}=\frac z{A_*-1},\quad H=z+v_*=L_r(z,1),\qquad
K=L_r(1,x),\quad 1<K<1+1/r.
$$
最后一式由 $K-1=(1-x)/(x^{-r}-1)<1/r$。又
$$
z-1+2v_*=(z-1)\coth(r\log z/2)>2/r,
$$
由 $\coth t>1/t,\ z-1>\log z$。所以 $H>1+1/r>K$。直接通分得
$$
\frac{v-v_*}{v}=\frac{x(H-K)}{K(z-x)}>0,\qquad
\frac{x^\kappa}{B_*}=\frac{x(K-1)}K .
\tag{12}
$$
我们还需要
$$
\frac{H-K}{z-x}\ge \frac{r(K-1)}2 .
\tag{13}
$$
把左式拆成在 $1$ 处经过数值 $1+1/r$ 的两段割线的加权平均。右段斜率 $(H-1-1/r)/(z-1)>1/2$，由上面的双曲不等式。左段斜率 $(1+1/r-K)/(1-x)\ge r(K-1)/2$，因这等价于
$$
x^{-r}-1\ge r(1-x)+\tfrac12 r^2(1-x)^2,
$$
而 $-r\log x\ge r(1-x)$。这样 (13) 成立。

由 (11)–(13)，
$$
\begin{aligned}
\varepsilon-T_r(z,1)^2
&=(v-v_*)(z-1+v+v_*)-v\,x^\kappa/B_*\\
&=\frac{v x}{K}\left[\frac{H-K}{z-x}(z-1+v+v_*)-(K-1)\right]\ge0 ,
\end{aligned}
$$
使用 $T_r(z,1)^2=v_*(z-1+v_*)$ 及 $z-1+v+v_*>2/r$。

### 4.2 逆幂插值轴

仍取 $y=1$。令 $f(t)=t^{-\kappa},\ V=-[1,z]f>0,\ W=[x,1,z]f>0$。直接从插值首项系数和一次差商得 $\eta=1+z+V/W$。有
$$
2W\ge \frac{\kappa+1}{z}V .
$$
为看清这个估计，由两次微积分基本定理（二阶差商的单纯形公式）
$$
2W=2\int_0^1\!\int_0^1(1-u)
 f''\big(ux+(1-u)((1-t)+tz)\big)\,dt\,du .
$$
$f''$ 递减，所以把自变量换成 $(1-t)+tz$ 得下界，再用 $f''(a)=(\kappa+1)(-f'(a))/a$ 和 $a\le z$ 即得。

由 $v>v_*$ 及 $q=\log z>0$，
$$
\frac{2h-1-z}{z}
>(1-e^{-q})\coth(rq/2)
\ge\frac q{1+q}\max\{1,2/(rq)\}\ge\frac{2}{r+2}.
$$
最后一步按 $q\ge2/r$ 或 $q\le2/r$ 即可。因 $r+2=\kappa+1$，这给 $2h>\eta$。

### 4.3 两个节点的估计

恢复一般 $y$。令 $u=\tfrac12\log(\alpha/\beta)\ge v=\tfrac12\log(z/y)>0$。由
$\sinh(\kappa u)>e^u\sinh((\kappa-1)u)$ 及 $\sinh t/\sinh((\kappa-1)t)$ 递减（对数求导，用 $t\coth t$ 递增），
$$
T_\kappa(\alpha,\beta)
=\beta e^u\frac{\sinh u}{\sinh(\kappa u)}
<\beta\frac{\sinh u}{\sinh((\kappa-1)u)}
\le y\frac{\sinh v}{\sinh((\kappa-1)v)}
<T_{\kappa-1}(z,y).
$$
至此 (10) 全部得到。

## 5. 非对角割线的相反符号

情形 II 任取一个非对角格，简记其谱为 $\alpha,\beta$、系数为 $\ell,\tau$。按 U14 和 U10，
$$
\ell=L_\kappa(\alpha,\beta),\quad \tau=T_\kappa(\alpha,\beta),\qquad
L_{\kappa+1}(\alpha,\beta)L_\kappa(\alpha,\beta)=\ell^2-\tau^2 .
$$
又 $[x,y,z]F=0$，即 $j-\eta h+\zeta=0$。因此
$$
\begin{aligned}
\frac{\chi_O}{a_0 [\beta,\alpha]\,t^\kappa}
&=\ell^2-\tau^2-\eta\ell+\zeta\\
&=(\ell-h)^2+(2h-\eta)(\ell-h)+\varepsilon-\tau^2>0.
\end{aligned}
$$
最后不等式由 (7)、(8)、(10)。分母严格正，这和 (6) 矛盾。两类均不可能，完成奇异支排除。
