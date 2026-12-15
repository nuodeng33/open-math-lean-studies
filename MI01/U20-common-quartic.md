# U20：非零双曲线的严格交错和共用四次式

**范围。** 继续 [U18](U18-degenerate-projection-hyperbola.md)、[U19](U19-scalar-corner-semigroup.md) 的投影退化分支。四格二阶可逆，两个正混合列，$2<p<3$ 的上界严格违例全局极值，均为假设。仍记
$$
 \theta(z)=a+z+c/z,\quad c\ne0,\qquad
 M=\gamma^{-(\kappa+1)}<1,\quad \kappa=2/(p-2).
$$
以下把全局四谱和局部八谱合在**一个**实变量上，推出一个严格正系数组合的四次式比较及至多六次的导数检验。是经典必要条件；未 Lean，不将可行性当反例，也还没排除此支。

## 1. 严格交错并有固定颜色

通篇 $z$ 作为谱变量。全局 $Z=Z_L$ 及 $Z_R$ 共谱，$Z_{ij}=E^L_{ij}(z)$ 与 $\widehat Z_{ij}=E^R_{ij}(z)$ 共谱（右侧的 $z$ 指 U18 的谱函数）。全局四个 $Z$ 特征值
$$
 z_1<z_2<z_3<z_4
$$
互异，否则 $\Theta_L=\theta(Z)$ 也重谱，违反 U17。所有全局和逐格谱点都非零、$\theta(z)>0$。两个轴必要时交换，设 $x=x_1<1$；由 U14 (1) 的四个合同式及 $\min_{\mathcal O}g>\max_{\mathcal D}g$，两轴不可能都大于 $1$。记 $y=x_2$，$x\ne y,\ y\ne1$，$x,y>0$。如以前，$\mathcal D=\{11,22\},\ \mathcal O=\{12,21\}$。

以左边固定一列为例，U18 给出
$$
 Z_j=\bigoplus_i Z_{ij}=Z+u_j u_j^T,\qquad
 c Z_j^{-1}=c Z^{-1}+v_j v_j^T .
$$
用秩一逆公式，$v_j$ 是 $Z^{-1}u_j$ 的非零倍数。若 $Z$ 的特征向量垂直于 $u_j$，它也垂直于 $v_j$，违反 U18 §3。故更新严格交错：每个区间
$$
 I_1=(z_1,z_2),\quad I_2=(z_2,z_3),\quad
 I_3=(z_3,z_4),\quad I_4=(z_4,\infty)
$$
都恰有本列一个局部特征值。确实特征式之比 $1-\sum_r |u_{j,r}|^2/(z-z_r)$ 各留数都非零。右侧固定一行同理（U18 §4 已定右侧同轴，左右交换后仍有可逆交叉块）。

所以每个区间恰有两个局部谱点，按重数数，来自一个对角对或非对角对。每行 $Z_{\mathcal O}-Z_{\mathcal D}$ 是正半定秩一，因 U18 (1) 及 $x<1$。两格无公共特征值，故严格交错，颜色固定为
$$
 \boxed{I_1:\mathcal D,\quad I_2:\mathcal O,\quad
 I_3:\mathcal D,\quad I_4:\mathcal O.}
\tag{1}
$$

令 $m$ 为全局负特征值个数。若 $c<0$，每一行或列的四个局部谱点也有 $m$ 个负点；若 $c>0$ 则有 $m-1$ 个，故此时 $m\ge1$。理由是
$$
 v_jv_j^T=-\frac{c}{1+u_j^TZ^{-1}u_j}
 (Z^{-1}u_j)(Z^{-1}u_j)^T,\qquad
 \frac{\det Z_j}{\det Z}=1+u_j^TZ^{-1}u_j .
$$
正秩一更新至多减少一个负点。这还表明若一个区间横跨零，该区间两个局部点仍严格同号。

## 2. 首一多项式的恒等式

置
$$
 H(z)=\det(zI-Z),\quad p_{ij}(z)=\det(zI-Z_{ij}),\quad
 A=p_{11}p_{22},\quad B=p_{12}p_{21}.
$$
用 $D_{ij,h}$ 表示 U18 的正对角核第 $h$ 元，以下 $d_{ij}=D_{ij,1}$，即 $d_{12}=x$、其余为 $1$。$\bar i=3-i,\ \bar j=3-j$。记
$$
 a_i=P_i^{-T}e_1,\quad b_j=U_j^{-T}e_1,\quad
 A_i=\|a_i\|^2,\quad B_j=\|b_j\|^2,
 \quad q_i=P_i e_2,\quad r_j=U_j e_2 .
$$
这些 $b_j,q_i,r_j$ 是本篇局部记号。由 U18 §4，
$$
 Z q_i=\lambda_i P_i e_1,\qquad Z_R r_j=\mu_j U_j e_1,\qquad
 \lambda_i\mu_j\ne0
$$
（按各自块嵌入）。局部 $Z_{ij},\widehat Z_{ij}$ 对 $q_i,r_j$ 分别给出相同作用，因为更新方向正交。令
$$
 l_i=\langle q_i,Zq_i\rangle/\|q_i\|^2,\quad
 l'_j=\langle r_j,Z_R r_j\rangle/\|r_j\|^2,\quad
 p_i^0(z)=\det(zI-Z[i,i])
$$
其中 $Z[i,i]$ 是总矩阵的对角块。固定一行取正交单位基沿 $a_i,q_i$；在此基下左局部矩阵与总对角块的右下元同为 $l_i$，非对角元同为 $\xi_i=\lambda_i/(\sqrt{A_i}\|q_i\|)\ne0$。于是由 U18 (1)，
$$
 p_{ij}=p_i^0-k A_i\frac{d_{\bar i j}}{d_{ij}}(z-l_i).
\tag{2}
$$
总交叉块 $k a_1a_2^T$ 还给出
$$
 H=p_1^0p_2^0-k^2 A_1 A_2(z-l_1)(z-l_2)
   =\boxed{\frac{A-x B}{1-x}} .
\tag{3}
$$
前式可按两行的 $q_i$ 坐标作 Schur 补，后式代入 (2)。右侧有相同公式，将 $k$ 换成 $w_1$，$A_i,l_i$ 换为 $B_j,l'_j$，核转置。

局部行列式还满足 $p_{ij}(0)=-\lambda_i\mu_j D_{ij,2}/d_{ij}$：在 $P_i$ 的列基下 $Z_{ij}$ 的第二列是 $(\lambda_i,0)^T$，第一列的第二元为 $-p_{ij}(0)/\lambda_i$。右侧在 $U_j$ 的列基下同理。由 $Z_{ij} T_{ij}=T_{ij}\widehat Z_{ij}$ 比较 $P_i e_2 (U_j e_1)^T$ 的系数即得。故
$$
 A(0)>0,\quad B(0)>0,\quad B(0)/A(0)=y/x,\qquad
 (-1)^m=\operatorname{sgn}(1-y).
\tag{4}
$$
首两项用 (1) 和每区间局部点同号；最后用 (3)。

## 3. 八个局部点和四个全局点上的精确高度

定义正量（在考察的谱点上）
$$
 F(z)=\frac{z^2}{\theta(z)^\kappa},\quad
 N=M k w_1(1-x)^2,\quad
 W_{ij}=M c_{ij}^2 g_{ij}^{-\kappa}.
$$
则有
$$
\begin{array}{ll}
 NF(z)=A(z)=xB(z) & (H(z)=0),\\
 NF(z)= W_{ij}\,xB(z) & (p_{ij}(z)=0,\ ij\in\mathcal D),\\
 NF(z)= W_{ij}\,A(z) & (p_{ij}(z)=0,\ ij\in\mathcal O).
\end{array}
\tag{5}
$$

先取全局单位奇异向量对 $u,v$ 满足 $Tv=\sigma u,\ T^T u=\sigma v$，对应谱点 $z$；$\sigma^2=\theta(z)^\kappa/M$。设
$$
 R_i=\langle q_i,u\rangle/\lambda_i,\qquad S_j=\langle r_j,v\rangle/\mu_j .
$$
由 $Z q_i=\lambda_i P_i e_1$ 得
$$
 \langle P_i e_1,u\rangle=z R_i,\qquad
 \langle a_i,u\rangle=A_i(z-l_i)R_i
$$
（展开 $P_i e_1$ 在 $a_i,q_i$ 两方向的坐标）；右侧同理。$R_i$ 均非零，否则 $u$ 的整块行消失，与 $\Theta_L$ 交叉块可逆矛盾；$S_j$ 同理。将 $Tv,T^Tu$ 分别投到 $a_i,b_j$，得到
$$
 \sigma A_i(z-l_i)R_i=z\sum_j d_{ij}S_j,\qquad
 \sigma B_j(z-l'_j)S_j=z\sum_i d_{ij}R_i .
\tag{6}
$$
同时由 $Zu=zu$，利用第 2 节二阶块的两个坐标消元，
$$
 p_i^0(z)R_i=k A_{\bar i}(z-l_{\bar i})R_{\bar i}.
$$
例如 $a_i$ 方向的方程是
$(z-Z[i,i]_{11})\sqrt{A_i}(z-l_i)R_i-\xi_i\lambda_i R_i/\|q_i\|
=k\sqrt{A_i}\langle a_{\bar i},u\rangle$，
其中 $11$ 在上述单位基中读取；不曾除以 $z-l_i$。结合 (2)、(6) 得
$$
 p_{ij}(z)R_i=\frac{kz}{\sigma d_{ij}}
 (d_{ij}d_{\bar i\bar j}-d_{\bar i j}d_{i\bar j})S_{\bar j}.
$$
右侧对格 $\bar i\bar j$ 同算，得到以 $w_1$ 替代 $k$、$S_{\bar j}$ 送回 $R_i$ 的等式。相乘并消去非零量：
$$
 p_{ij}(z)p_{\bar i\bar j}(z)
 =\frac{k w_1 z^2(1-x)^2}{\sigma^2 d_{ij}d_{\bar i\bar j}}.
$$
这证明 (5) 第一行。

对格 $ij$ 的一个局部谱点，选该格奇异向量使其同时是相应左右 $Z$ 边际的特征向量；两边由相似及对称性交织，故可这样选，包括奇异值相同的情形。此时
$\sigma^2=c_{ij}^2 g_{ij}^{-\kappa}\theta(z)^\kappa$。(6) 只剩单格，且 $R_i,S_j$ 仍非零，故
$$
 \sigma^2 A_iB_j(z-l_i)(z-l'_j)=z^2 d_{ij}^2.
$$
另一方面 (2) 及其右侧版本分别给
$$
 p_{i\bar j}(z)=-kA_i\frac{d_{ij}d_{\bar i\bar j}-d_{\bar i j}d_{i\bar j}}
 {d_{ij}d_{i\bar j}}(z-l_i),\quad
 p_{\bar i j}(z)=-w_1B_j\frac{d_{ij}d_{\bar i\bar j}-d_{\bar i j}d_{i\bar j}}
 {d_{ij}d_{\bar i j}}(z-l'_j).
$$
相乘即得 (5) 后两行。

## 4. 严格权重间隙与一条共同比较曲线

每行每列都有 $\sum W_{ij}<1$。例如固定一行 $i$，置 $S=CC^T,\ B_*=S^{1/\kappa}$，两特征值为 $0<\lambda<\mu$。原压缩梯度 $B_* C=(g_{ij}c_{ij})$，且 $B_*$ 交叉项正、$\det C>0$，所以
$$
 \lambda<g_{\mathcal D}<\mu<g_{\mathcal O}.
$$
确实此行两比值 $g$ 严格大于 $(B_*)_{ii}\ge\lambda$，非对角的比值较大，而 $\mu$ 是以 $c_{ij}$ 乘正首右奇异向量对应坐标为权的两比值均值。对 $n=0,1,2$，将 $B_*^rCC^TB_*^s,\ r+s=n,\ r,s\in\{0,1\}$ 读第 $i$ 个对角元，得
$$
 \sum_{\zeta=\lambda,\mu}\|\Pi_\zeta e_i\|^2\zeta^{\kappa+n}
 =\sum_j c_{ij}^2 g_{ij}^n .
$$
所以左减右的四个权（把 $\zeta^\kappa$ 算在左权内）是该四点三阶差商权的严格负倍数，因它们消去二次以下多项式且首项正。作用在 $t^{-\kappa}$ 上，由严格负的三阶导数，得到 $1-\sum_j c_{ij}^2 g_{ij}^{-\kappa}>0$。右侧同理。乘 $M<1$ 即得所需。

每格对角与每格非对角共享一行或一列，故可取
$$
 \max_{\mathcal O}W_{ij}<\eta<1-\max_{\mathcal D}W_{ij}.
$$
设
$$
 L(z)=\eta A(z)+(1-\eta)xB(z).
$$
由 (5)，$L=NF$ 在四个全局点成立，在**所有**局部点则 $L>NF$；$L$ 的首项和常数项严格正。这里不是逐格挑选四次式。

在 $z\ne0,\ \theta(z)>0$ 上设 $R(z)=L(z)\theta(z)^\kappa/z^2$，于是 $R=N$ 在全局点、$R>N$ 在局部点。$R'$ 的符号正是
$$
 D(z)=z(z^2+az+c)L'(z)+
 ((\kappa-2)z^2-2az-(\kappa+2)c)L(z)
\tag{7}
$$
的符号，因 $z(z^2+az+c)=z^2\theta(z)>0$。该多项式恰六次。特别地，若四个全局点全为正，则 $m=0,\ c<0$；全为负则 $m=4$，若还 $c<0$ 则同样没有点跨越零。这两种 $c<0$ 单支情形中，所有局部点和全局点都在 $\theta>0$ 的同一实区间内（$\theta$ 在每支严格增）。按 (1) 依次比较四个全局点及每个右空档的一点，函数值在 $N$ 和严格大于 $N$ 之间交替，故 $D$ 在该区间内必须有六个互异根，已达到次数上限；$R-N$ 按重数至少七个零点。末句也可用水平线 $N+\epsilon$ 作七次介值再令 $\epsilon\downarrow0$，或注意每两个相邻的局部高点之间有一个全局等值点，一个这样的开区间至少贡献两个重数零点。此乃必要检验，未说明这些等式确能同时满足。
