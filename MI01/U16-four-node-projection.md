# U16：四谱插值、交叉投影与正行列式的退化条件

**结论与范围。** 继续 [U15](U15-singular-exclusion.md) 的二阶块上界极值约简。设 $2<p<3$，严格违例全局极值有两正混合列，支持压缩后四格均为可逆二阶块；沿用 [U12](U12-twisted-reconstruction.md) 的实规范，压缩表 $C$ 满足 $\det C>0$。由 U13、U15，$\Delta=\operatorname{diag}(x_1,x_2)$ 两个正谱值不同且都不等于 $1$，$T$ 可逆。

本篇证明：**若 $x_1,x_2$ 均小于 $1$，则以下左右交叉投影的两列必线性相关**；若独立，则交叉比必须严格跨越 $1$，并给出此时三条纯谱乘积关系。只是经典必要条件；没有假定投影的一般位置，更未排除所有可逆极值，未 Lean。

## 1. 两列应怎样取

写 $Q_L=TT^T,\ Q_R=T^TT,\ \kappa=2/(p-2)>2,\ M=\gamma^{-(\kappa+1)}$，以及
$$
\Theta_L=\gamma^{-p/2} Q_L^{1/\kappa},\quad
\Theta_R=\gamma^{-p/2} Q_R^{1/\kappa},\quad
G=\Theta_L T=T\Theta_R .
$$
所以 $Q_L=\Theta_L^\kappa/M$，右边同理。对两四阶矩阵 $X_L,X_R$，令
$$
\Phi(X_L,X_R)=
\binom{\operatorname{off}\big(P_1^T(X_L)_{12}P_2\big)}
{\operatorname{off}\big(U_1^T(X_R)_{12}U_2\big)},\qquad
\operatorname{off}H=(H_{12},H_{21})^T .
$$
内层下标 $12$ 指二阶交叉块，外层 $\operatorname{off}$ 取其变换后的两个非对角元。简记 $\Phi f=\Phi(f(\Theta_L),f(\Theta_R))$。由 U08 规范，$\Phi 1=\Phi t=0$。考察
$$
A_0=\Phi(Q_L,Q_R),\qquad B_0=\Phi(Q_L^{-1},Q_R^{-1}).
$$
下文反设或假设这两个实四向量独立。于是 $\Theta_L$ 必有四个不同的正谱值 $0<\theta_1<\cdots<\theta_4$，否则模去常数和一次函数后，谱函数的像空间至多一维。若同一取向中两个二维分量已经独立，也足够。

## 2. 两组交叉恒等式

沿用 $M_i=P_i^TP_i,\ N_j=U_j^T U_j,\ \mu_i=\det P_i>0,\ \nu_j=\det U_j>0$，以及 U10 的 $m_i,n_j$、U11 的
$$
\ell=\begin{pmatrix}a&b\\c&d\end{pmatrix},\quad
\tau=\begin{pmatrix}A&B\\ C_0&D\end{pmatrix},\qquad
u=b-a,\ v=c-d,\ w=c-a,\ z=b-d,\quad L=u+v=w+z.
$$
设 $E=AD-BC_0,\ H=bc-ad,\ E_2=AD(b+c)-BC_0(a+d),\ H_2=ac z+bd w$。则
$$
\begin{aligned}
L\,\Phi(GT^T,G^TT)&=H A_0-E(\det T) B_0,\\
L\,\Phi(GG^T,G^TG)&=H_2 A_0-E_2(\det T) B_0.
\end{aligned}
\tag{1}
$$

给出两侧的计算。先算左侧两个分量；令
$$
Y_1=M_1N_1M_2,\qquad Y_2=M_1\Delta N_2M_2,\qquad
E_1=\mu_1(A\nu_1I+B\nu_2\operatorname{adj}\Delta),\qquad
F_1=\mu_2(C_0\nu_1 I+D\nu_2\Delta).
$$
和 U15 §3 同理，
$$
P_1^T(Q_L)_{12}P_2=Y_1+Y_2,\qquad
P_1^T(GT^T)_{12}P_2
=aY_1+bY_2-E_1M_2=cY_1+dY_2-M_1F_1.
\tag{2}
$$
记 $R=(I-\Delta)^{-1}$。由核心矩阵的逆 $\begin{psmallmatrix}R&-\Delta R\\-R&R\end{psmallmatrix}$，
$$
P_1^T(Q_L^{-1})_{12}P_2=-R(N_1^{-1}\Delta+N_2^{-1})R,\qquad
\det T=\mu_1\mu_2\nu_1\nu_2(1-x_1)(1-x_2).
$$
故对 $i\ne j$，
$$
(\det T)\big[P_1^T(Q_L^{-1})_{12}P_2\big]_{ij}
=\mu_1\mu_2(\nu_1 n_2+x_j\nu_2 n_1).
\tag{3}
$$
将 (2) 的两个等值表达分别乘 $v,u$ 相加，再用
$u m_1=A n_1-B n_2,\ v m_2=-C_0 n_1+D n_2$，得到 (1) 第一行左侧分量；这里无需 $u,v$ 非零。

再由 $G_{ij}=\ell_{ij}T_{ij}-\tau_{ij}T_{ij}^\sharp$，
$$
\begin{aligned}
P_1^T(GG^T)_{12}P_2
={}&ac Y_1+bd Y_2-\mu_1(cA\nu_1 I+dB\nu_2\operatorname{adj}\Delta)M_2\\
&-\mu_2 M_1(aC_0\nu_1 I+bD\nu_2\Delta)\\
&+\mu_1\mu_2(AC_0\nu_1^2 N_1^{-1}+BD\nu_2^2(\operatorname{adj}\Delta)N_2^{-1}).
\end{aligned}
$$
乘 $L$ 后减 $H_2(Y_1+Y_2)$，首两项变成 $(bd-ac)(-wY_1+zY_2)$，按 (2) 括号内即 $E_1M_2-M_1F_1$。取 $ij$ 元除去 $-\mu_1\mu_2$，得到
$$
\begin{aligned}
&v[(b+c)A\nu_1+(a+d)B\nu_2 x_j]m_2\\
&\quad+u[(a+d)C_0\nu_1+(b+c)D\nu_2 x_j]m_1\\
&\quad+L(AC_0\nu_1 n_1+BD\nu_2 x_j n_2)
=E_2(\nu_1 n_2+x_j\nu_2 n_1).
\end{aligned}
$$
用上面的核方程即可，结合 (3) 得第二行左侧分量。

对右侧分量，在 $T^T$ 上做相同运算。为清楚说明 $\Delta$ 的位置，转置后同时交换块行与块列，把特殊格恢复到 $12$；并将该特殊格的正对角核仍记为 $\Delta$。变换后的 $P_i$ 是 $U_{3-i}$，$U_j$ 是 $P_{3-j}$。标量表仅交换 $a,d$ 和 $A,D$，$L,E,H,E_2,H_2$ 不变（用 $H_2=(a+d)H-adL$）。这将右侧二阶交叉块转置，只交换两非对角元，故 (1) 原样成立。

## 3. 四个节点的系数

在四个 $\theta_i$ 上唯一插值
$$
\begin{aligned}
t^{\kappa+1}&=h\,t^\kappa-b_1t+c_1-d_1t^{-\kappa},\\
t^{\kappa+2}&=j\,t^\kappa-b_2t+c_2-d_2t^{-\kappa}.
\end{aligned}
\tag{4}
$$
$h,j,b_i,c_i,d_i$ 都严格正。这由指数依次为 $-\kappa,0,1,\kappa$ 的广义 Vandermonde 正性与 Cramer 法则得到，见 U13 §3。记 $r=d_2/d_1$。以下第 4 节单独证明
$$
r<2h,\qquad \epsilon=h^2-j>0.
\tag{5}
$$
把 (4) 投影并除以 $M$，(1) 两行给出，因 $A_0,B_0$ 独立，
$$
Lh=H,\quad Lj=H_2,\qquad
L d_1/M^2=E\det T,\quad
L d_2/M^2=E_2\det T.
\tag{6}
$$
若 $L=0$ 则 $H=E=0$，即 $\{a,d\}=\{b,c\}$ 为相同多重集。把相同 $\ell$ 配对，因 $g$ 非对角严格大于对角，由 U11 §1 的 $l$ 和 $\tau/\ell$ 对形状比严格递增，必有对应对角 $\tau$ 严格更大，故 $AD>BC_0$，与 $E=0$ 矛盾。

所以 $L\ne0$。从 $H_2=(a+d)H-adL=(b+c)H-bcL$ 及 (6) 得
$$
(h-a)(h-d)=(h-b)(h-c)=\epsilon>0.
\tag{7}
$$
又 $E_2=(a+d)E+LAD=(b+c)E+LBC_0$，因此
$$
r=a+d+\frac{\det T}{M^{-2}d_1}AD
=b+c+\frac{\det T}{M^{-2}d_1}BC_0.
\tag{8}
$$
若 $\det T>0$，由 U14 (1) 的同样合同及 $\min_{\mathcal O}g>\max_{\mathcal D}g$，不可能两根都大于 $1$，故两根均小于 $1$。这使每个非对角边际相对相邻对角边际之差正定，故 $u,v,w,z>0$（U14 §1 的均值证明）。此时
$$
h=H/L=(az+bw)/(w+z)<b,\qquad h<c
$$
（后者可交换 $b,c$），由 (8) 得 $r>b+c>2h$，与 (5) 矛盾。这证明了文首的投影退化结论。

余下独立情形必 $\det T<0$，即 $x_1,x_2$ 严格跨越 $1$。记 $\mathcal D=d_1/(\prod_i\theta_i)^{\kappa/2}>0$，由 $|\det T|=(\prod_i\theta_i)^{\kappa/2}/M^2$，(8) 可重写为
$$
AD=\mathcal D(a+d-r),\qquad BC_0=\mathcal D(b+c-r).
\tag{9}
$$
还须 (7) 成立。没有在这一步假设 $u,v,w,z$ 的符号。

## 4. 四谱比值的严格界

给出自包含证明。置 $y_i=\log\theta_i$，记
$$
D(\lambda)=\det(e^{\lambda_i y_j})_{1\le i,j\le4},\qquad
V(\lambda)=\prod_{i<j}(\lambda_j-\lambda_i),\qquad Z(\lambda)=D(\lambda)/V(\lambda).
$$
这里 $D(\lambda)$ 是本节的行列式，有别于局部系数 $D=\tau_{22}$。当 $\lambda_1<\cdots<\lambda_4$ 时，$D(\lambda)>0$。用 $e_4$ 表示第四坐标向量。Cramer 法则给
$$
h=\frac{D(\lambda+e_4)}{D(\lambda)},\quad
j=\frac{D(\lambda+2e_4)}{D(\lambda)},\quad
r=\frac{D(\mu+e_4)}{D(\mu)},\qquad
\lambda=(-\kappa,0,1,\kappa),\quad
\mu=(-1,0,\kappa-1,\kappa).
\tag{10}
$$
其中 $r$ 的分子、分母原先共同的前三个指数为 $0,1,\kappa$，最后指数是 $\kappa+2$ 或 $\kappa+1$；所有指数同减 $1$ 不改比值。

**未归一化比值。** 严格递增且无交叉的指数区间中，$D(\lambda+e_4)/D(\lambda)$ 随任一前三项指数严格增加。确实，固定其余两行，对一个较小的指数 $u$ 及第四指数 $v$ 取 $u<u'<v<v'$，并要求固定两行的相对次序不变。用 $D(u,v)$ 表示按原所在行放入两个参数的行列式，则
$$
D(u,v)D(u',v')-D(u,v')D(u',v)=D(u,u')D(v,v')>0 .
$$
等式是模掉固定两行后二维行列式恒等式；右端两因子按递增次序重排的符号相同，因为两处都跨越了同样数目的固定行。故
$D(\lambda+2e_4)/D(\lambda+e_4)$ 严格小于把前三个指数也各自加 $1$ 后的相同比值（从第三个指数往前加），而全体同移不改比值。得到 $j/h<h$，即 $\epsilon>0$。

**归一化比值方向相反。** 事实上 $Z$ 有严格正的连续延拓，$\log Z$ 任意两个不同坐标的混合二阶导数非正。为直接证明，取各层递增实数组 $y^{(m)}$，第 $4$ 层固定 $y^{(4)}=y$，各层交错
$$
y_j^{(m+1)}\le y_j^{(m)}\le y_{j+1}^{(m+1)},\qquad 1\le j\le m<4.
$$
这是 Gelfand–Tsetlin 多面体，令 $S_m=\sum_j y_j^{(m)},\, S_0=0$。有
$$
Z(\lambda)=\int \exp\left(\sum_{m=1}^4 \lambda_m(S_m-S_{m-1})\right)\prod_{m<4,j}dy_j^{(m)}.
\tag{11}
$$
可从一层开始递推：在第 $n$ 层固定时先对以下 $n-2$ 层使用归纳式，再对第 $n-1$ 层各自区间独立积分。除去 $e^{\lambda_n S_n}$，相应行列式每列变为
$$
\frac{e^{(\lambda_i-\lambda_n)y_{j+1}^{(n)}}-e^{(\lambda_i-\lambda_n)y_j^{(n)}}}{\lambda_i-\lambda_n},\qquad i,j<n .
$$
这正是原 $n$ 阶行列式各列先除以 $e^{\lambda_n y_j^{(n)}}$、相邻列作差、沿最后一行展开后，除以 $\prod_{i<n}(\lambda_n-\lambda_i)$ 并去掉公共指数因子的结果。连同较低阶 Vandermonde 给出 (11)。积分也定义了重合指数的光滑正延拓。$Z$ 对指数对称。

按对称性只需看第一与第四坐标。混合导数是按 (11) 的归一化权重计算的 $\operatorname{Cov}(S_1,S_4-S_3)=-\operatorname{Cov}(S_1,S_3)\le0$。这里用到的正相关可直接从有限格证明：

- 将全部自由坐标限制于 $[y_1,y_4]$ 的有限等距网格。每个约束 $a\le b$ 用权重 $\exp(-N(a-b)_+)$ 代替其指示函数。乘上线性指数权重，得到严格正的权函数 $w$ 满足
$w(u\vee v)w(u\wedge v)\ge w(u)w(v)$，其中取逐坐标最大、最小。因为 $(a'-b)_+-(a-b)_+$ 在 $a'>a$ 时随 $b$ 非增，单个约束就有此性质；常量端点与一元指数亦满足。
- 这种权下任意两个坐标递增函数非负相关。对坐标数归纳，一维由独立副本的同向差分乘积非负。固定最后一坐标，条件分布仍有该权性质；最后坐标从 $s$ 增至 $t$ 时条件密度比正比于 $w(\cdot,t)/w(\cdot,s)$，这是坐标递增函数。由归纳的相关性，任一递增函数的条件均值随最后坐标非减。对条件协方差和条件均值的协方差分别使用归纳与一维结论，完成归纳。
- 先让网格步长趋零再令 $N\to\infty$，用紧盒上的积分及有界收敛，即得 (11) 中 $S_1,S_3$ 非负相关。所有归一化分母的极限严格正。

于是 $Z(\lambda+e_4)/Z(\lambda)$ 随前三个坐标分别非增。由于 $\mu_1>\lambda_1,\ \mu_2=\lambda_2,\ \mu_3>\lambda_3,\ \mu_4=\lambda_4$，由 (10) 得
$$
\frac rh\le
\frac{V(\mu+e_4)/V(\mu)}{V(\lambda+e_4)/V(\lambda)}
=\frac{2(\kappa+2)/\kappa}
{(2\kappa+1)(\kappa+1)/(2\kappa(\kappa-1))}
<2.
$$
严格不等式等价于 $2(\kappa+2)(\kappa-1)<(2\kappa+1)(\kappa+1)$。至此 (5) 与本篇结论都已证明。上述交错积分和格上正相关是经典工具，这里不作首创声明。
