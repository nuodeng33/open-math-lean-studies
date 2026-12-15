# U23：正行列式只余二正二负与 Perron 核

**范围。** 沿用 [U20](U20-common-quartic.md)、[U22](U22-single-branch-exclusion.md)。对两个正混合列、真实块阶 $2$、$2<p<3$ 的严格违例全局极值，若 $\det T>0$，则 U16 使投影退化，U19 使双曲线常数非零。这里证明：

1. 不论双曲线常数哪种符号，总 $Z$ 都必须恰好二正二负。
2. [U10](U10-resonance.md) 的核向量 $(m_1,-m_2,n_1,-n_2)$ 经公共符号调整必须逐项正；共振矩阵是半正定的单核矩阵。
3. 负乘积时，每个非对角格的较小 Euler 特征值都严格超过至少一个对角格的 $\ell$，并给出控制奇异值方向的精确双曲公式。

这些结论仍未排除二正二负，未讨论负行列式，未 Lean。

## 1. 两轴同时小于一时的核符号

沿用 $x,y$ 为两轴交叉比；$\det T>0$ 迫二者都小于一（U16 §3）。以下
$$
 \ell=\begin{pmatrix}a&b\\ c_1&d\end{pmatrix},\quad
 \tau=\begin{pmatrix}A&B\\ C_0&D\end{pmatrix},\quad
 u=b-a,\ v=c_1-d,\ w=c_1-a,\ z_0=b-d .
$$
因 U14 (1) 的四个 Euler 边际之差正定，每个非对角格的两谱值 $\alpha,\beta$ 分别严格大于每个对角格的两谱值。故 $u,v,w,z_0$ 都正。并且
$$
 \ell+\tau=\frac{\alpha^{\kappa/2+1}-\beta^{\kappa/2+1}}
 {\alpha^{\kappa/2}-\beta^{\kappa/2}}
$$
按相同的加权均值理由也严格增加，重根用连续值。于是
$$
 u+B>A,\quad w+C_0>A,\quad v+C_0>D,\quad z_0+B>D .
\tag{1}
$$

**排除 $m_i,n_j$ 四者同号。** 假设它们全正。U10 给
$$
\begin{aligned}
 A n_1&=u m_1+B n_2,& D n_2&=v m_2+C_0 n_1,\\
 A m_1&=w n_1+C_0m_2,& D m_2&=z_0 n_2+B m_1.
\end{aligned}
\tag{2}
$$
若 $m_1\le n_2,\ m_2\ge n_1$，由 (1) 两条含 $A$ 的式子分别迫 $n_1>m_1,\ m_1>n_1$。若 $m_1\ge n_2,\ m_2\le n_1$，两条含 $D$ 的式子同样矛盾。因此 $m_1-n_2,\ m_2-n_1$ 必须严格同号。利用转置对称性可设两者都正。若 $n_1\le n_2$，则 $u m_1\le (A-B)n_2<u n_2$；若 $n_2\le n_1$，则 $v m_2\le(D-C_0)n_1<v n_1$。两者都不可能。这就排除了公共同号。

U10 的矩阵写成
$$
 \mathcal R=\begin{pmatrix}U&-G\\-G^T&V\end{pmatrix},
 \qquad U=\operatorname{diag}(u,v),\quad V=\operatorname{diag}(w,z_0),\quad
 G=\begin{pmatrix}A&B\\C_0&D\end{pmatrix}.
$$
$U^{-1/2}G V^{-1/2}$ 每元严格正。U10 的核给它一对奇异值为一的左右向量，分别是 $U^{1/2}(m_1,-m_2)^T$ 与 $V^{1/2}(n_1,-n_2)^T$。最大奇异值单重且左右向量可同时取逐项正，另一对若非零奇异值则各有两个严格异号坐标；这从两个 Gram 阵的非对角元正及正交性即得。若实际核不属前者，四个 $m_i,n_j$ 不能有零，各自成对同号，并由上一段知两对符号相反。

## 2. 总谱只可能二正二负

由 U20 (4)，总负点数 $m$ 偶。$c<0$ 时，U22 已排除 $m=0,4$。$c>0$ 时，由 U20 §1 有 $m\ge1$。还须排除 $c>0,m=4$。

仍令 $\lambda_i,\mu_j$ 表示 U20 的传递系数，即 $ZP_i e_2=\lambda_i P_i e_1,\ Z_R U_j e_2=\mu_j U_j e_1$。在 $c>0,m=4$ 情形，每个行列局部都有三个负点，故两对角格都负定、两非对角格都不定。由 U20 §2 的
$$
 p_{ij}(0)=-\lambda_i\mu_j D_{ij,2}/D_{ij,1},
\tag{3}
$$
知 $\lambda_1,\lambda_2$ 异号，$\mu_1,\mu_2$ 异号，且 $\lambda_i\mu_i<0$。又总 $Z,Z_R$ 负定，故 $\lambda_i m_i<0,\ \mu_j n_j<0$。所以 $n_1,n_2$ 异号、$m_1,n_1$ 异号。式 $u m_1=A n_1-B n_2$ 立即矛盾。

$c>0,m=2$ 情形，每行列局部只有一个负点，两非对角格都正定、两对角格都不定。由 (3) 两对传递系数各自异号，且 $\lambda_i\mu_i>0$。从每个非对角格取 $P_i e_2,U_j e_2$ 方向的二次型，得 $\lambda_i m_i>0,\ \mu_j n_j>0$。故 $(m_1,-m_2,n_1,-n_2)$ 四坐标同号。

$c<0,m=2$ 情形，每行列局部各有两个负点，故四格全不定。由 (3) 可设 $\lambda_i,\mu_j$ 全正（如 U22 用公共轴翻转和物理反射）。由 U18 的谱空间分解，$\Phi(Q_L^{-1},Q_R^{-1})$ 与 $\Phi(Z_L^2,Z_R^2)$ 成比例，比例非零，因 U18 §1 已知前者非零；后者的四个坐标为
$$
 (k\lambda_2,k\lambda_1,w_1\mu_2,w_1\mu_1),
$$
全部严格正。因此逆投影的四坐标同号。若非首奇异值核，按第 1 节末段，两 $m_i$ 必严格同号，两 $n_j$ 严格同号，且这两对相反。可是 U16 (3) 左侧逆投影的两个坐标是 $n_1,n_2$ 的严格正系数组合，右侧两个坐标是 $m_1,m_2$ 的严格正系数组合（对 $T^T$ 同时交换行列后应用同式，$\det T>0$）。矛盾。

综上只余 $m=2$，而且两种符号下都必须为最大奇异值一的核，故 $\mathcal R\succeq0$，由 U11 知核恰一维。以逐项正的核向量作对角合同，所得即严格正边权的四环 Laplacian。一个直接推论是
$$
 uw>A^2,\quad u z_0>B^2,\quad v w>C_0^2,\quad v z_0>D^2 ;
$$
例如 $u m_1>A n_1,\ w n_1>A m_1$ 在逐项正核规范下成立。

## 3. 负乘积时的精确角公式

以下只取 $c<0,m=2$，保持 $\lambda_i,\mu_j>0$。由上述逐项同号的核，直接把同号为正的对角格称为 $D_+$，另一个称为 $D_-$，保留原下标。

在任一格，局部 $Z$ 两谱点写成 $-r<0<s$，$r,s>0$，相应两奇异值为 $\sigma_-,\sigma_+$，令
$$
 J=\frac{r+s}{2\sqrt{rs}},\qquad q=\log(\sigma_+/\sigma_-).
$$
则
$$
 \boxed{q=\operatorname{arsinh}(m_iJ)+\operatorname{arsinh}(n_jJ).}
\tag{4}
$$
证明：用 U20 的 $(l_i,\xi_i)$ 和右侧对应的 $(l'_j,\xi'_j)$。有 $\xi_i,\xi'_j>0$，
$$
 l_i/\xi_i=m_i,\quad l'_j/\xi'_j=n_j,\quad
 (l_i+r)(s-l_i)=\xi_i^2,\quad (l'_j+r)(s-l'_j)=(\xi'_j)^2 .
$$
前两式由定义直接代入；后两式是该二阶对称矩阵在第二对角元处的特征多项式取值。由 U20 §3 局部投影得
$$
 q=\frac12\log\frac{s(l_i+r)}{r(s-l_i)}
   +\frac12\log\frac{s(l'_j+r)}{r(s-l'_j)} .
$$
两个半对数取双曲正弦分别为 $m_i J,n_j J$，得 (4)。这包括两奇异值相同的情形。

于是 $q$ 在 $D_+$ 严格正、在 $D_-$ 严格负。每个非对角格的 $m_i,n_j$ 异号。若 $|m_i|\ne |n_j|$，则
$$
 0< |q|<\left|\log\frac{|m_i|}{|n_j|}\right|.
$$
确实 $\operatorname{arsinh}(aJ)-\operatorname{arsinh}(bJ)$ 在 $a>b>0$ 时随 $J$ 严格增加，极限是 $\log(a/b)$。若绝对值相同，$q=0$。因此非对角格的小大奇异值比 $R=e^{-|q|}$ 严格大于两绝对值之比的较小者，除非两者相等，此时 $R=1$。

最后按 (2)，每行的 $E_i=\ell_{ij}+\tau_{ij} n_j/m_i$ 不依赖列，每列的 $F_j=\ell_{ij}+\tau_{ij} m_i/n_j$ 不依赖行。在对角格二者都严格大于本格 $\ell$。在非对角格二者的较小者为
$$
 \ell-\tau\max\{|m_i|/|n_j|,\ |n_j|/|m_i|\}
 \ \le\ \ell-\tau/R=\beta,
$$
其中末式由 U10 的形状公式。因此非对角格的较小 Euler 谱值严格大于至少一个对角格的 $\ell$。这比单用两个轴的正定增量得出的 $\beta_{\mathcal O}>\beta_{\mathcal D}$ 更强，仍不声称已经排除全部二正二负构型。
