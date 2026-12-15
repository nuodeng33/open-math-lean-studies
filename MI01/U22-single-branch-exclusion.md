# U22：排除非零双曲线的同号、负乘积分支

**结论。** 在 [U20](U20-common-quartic.md) 的退化投影极值条件下，若 $c<0$，则四个全局 $z$ 不可能全同号。这把 [U21](U21-cubic-single-branch.md) 的同号排除窗扩到该单支全部参数。证明分两种投影符号，分别用三点差商的曲率界、三次式的平移根乘积。仍是两个正混合列、每格二阶块且假设全局严格违例的必要排除；异号、$c>0$ 和 U16 独立投影情形均不在本篇结论内。经典，未 Lean。

## 1. 同号时的严格反向核

反设 $c<0$ 且四个 $z$ 同号。如 U21 换到全正支。为避免标量冲突，将 U20 的双曲线写成
$$
 \theta(z)=a_0+z-\delta/z,\qquad \delta=-c>0,
 \quad 0<z_1<\cdots<z_4,\quad
 0<t_1<\cdots<t_4,\quad t_i=\theta(z_i).
$$
U21 已给出 $a_0>0$。沿用 [U16](U16-four-node-projection.md) 的记号
$$
 \ell=\begin{pmatrix}a&b\\c_1&d\end{pmatrix},\qquad
 \tau=\begin{pmatrix}A&B\\ C_0&D\end{pmatrix},\quad
 L=b+c_1-a-d,\quad E=AD-BC_0,\quad
 h_*=\frac{bc_1-ad}{L}.
$$
这里 $c_1$ 是局部系数，不是双曲线常数。由 U20 (1) 的严格颜色交错和正支的单调性，对任意对角格 $i$ 与非对角格 $j$，其 Euler 两谱点满足
$$
 t_1<\beta_i<t_2<\beta_j<t_3<\alpha_i<t_4<\alpha_j .
\tag{1}
$$
注意 $\alpha,\beta$ 这里代表 U14 的谱值，非 U20 的 $z$ 根。因 $\ell=L_\kappa(\alpha,\beta)$ 随两端点严格增加且大于 $\alpha$（U14 §1），有
$$
 t_3<\max(a,d)<h_*<\min(b,c_1),\qquad L>0.
\tag{2}
$$
例如 $L(h_*-a)=(b-a)(c_1-a)$，其余同理。

由 U20 §2 中 $p_{ij}(0)=-\lambda_i\mu_j D_{ij,2}/D_{ij,1}>0$，可设全部 $\lambda_i>0,\mu_j<0$。若须换号，同步翻转四个外因子的第二轴，再在各物理行列乘反射以保持外因子正行列式。因 $Z,Z_R$ 正定，$Z P_i e_2=\lambda_i P_i e_1,\ Z_R U_j e_2=\mu_j U_j e_1$ 得实际归一化 Gram 非对角元满足
$$
 m_1,m_2>0,\qquad n_1,n_2<0 .
$$
令 $n'_i=-n_i>0$。U10 的核方程成为
$$
\begin{aligned}
 (b-a)m_1&=B n'_2-A n'_1,&
 (c_1-d)m_2&=C_0 n'_1-D n'_2,\\
 (c_1-a)n'_1&=C_0m_2-A m_1,&
 (b-d)n'_2&=B m_1-D m_2.
\end{aligned}
$$
首行两式的严格正性给 $E<0$；分组乘第一、四式和第二、三式，得到
$$
 (b-a)(b-d)<B^2,\qquad
 (c_1-a)(c_1-d)<C_0^2.
\tag{3}
$$

## 2. 交叉投影是带权的两个相邻差商之差

对总谱函数 $f$ 置
$$
 \mathcal P(f)=[z_1,z_2,z_3,z_4]\, z f(\theta(z)),\qquad
 P_q=\mathcal P(t^q).
$$
U18 给 $1,z,1/z$ 均在 $\Phi$ 的核，故三次插值后除以 $z$ 得
$\Phi(f)=\mathcal P(f)\Phi(Z^2)$，这里 $Z^2$ 包含左右相应算子。$\Phi(Z^2)$ 第一坐标为
$(P_1 e_1)^T Z^2 P_2 e_2=k\lambda_2>0$，向量按所在块嵌入。由 U16 (3)，$n_1,n_2<0$ 且 $\det T>0$，$\Phi(Q^{-1})$ 第一坐标严格负（按 U20 (4) 两个交叉比都小于 $1$）。因 $Q^{-1}=M\Theta^{-\kappa}$，故 $P_{-\kappa}<0$。

把 U16 (1) 两行分别投成标量，第一行直接用，第二行减去第一行的 $b+c_1$ 倍再整理。用该篇
$H_2=(b+c_1)(bc_1-ad)-bc_1L$ 和 $E_2=(b+c_1)E+LBC_0$，得到
$$
\begin{aligned}
 \mathcal P(t^\kappa(t-h_*))&=-E\,\rho\, P_{-\kappa}/L<0,\\
 \mathcal P(t^\kappa(t-b)(t-c_1))&=-BC_0\,\rho\,P_{-\kappa}>0,
 \qquad \rho=M^2\det T>0.
\end{aligned}
\tag{4}
$$

令 $\Pi=z_1z_2z_3z_4$ 及
$$
 \omega_i=z_i\prod_{j\ne i}\left(1+\frac{\delta}{z_i z_j}\right)>0.
$$
因 $t_i-t_j=(z_i-z_j)(1+\delta/(z_i z_j))$，
$\mathcal P(f)=[t_1,t_2,t_3,t_4](\omega f)$。两权相减还给
$\omega_i-\omega_j=(t_i-t_j)(1-\delta^2/\Pi)$，即权恰是 $t$ 的仿射函数。因此
$$
 \mathcal P(f)=
 \frac{\omega_4[t_2,t_3,t_4]f-\omega_1[t_1,t_2,t_3]f}{t_4-t_1}.
\tag{5}
$$

## 3. 正投影：曲率不可过小

先设 $P_\kappa>0$。写 $D_+=[t_2,t_3,t_4]$，$D_-=[t_1,t_2,t_3]$；令
$$
 h_\pm=\frac{D_\pm t^{\kappa+1}}{D_\pm t^\kappa},\quad
 j_\pm=\frac{D_\pm t^{\kappa+2}}{D_\pm t^\kappa},\quad
 \epsilon_\pm=h_\pm^2-j_\pm,\qquad
 h=P_{\kappa+1}/P_\kappa,\quad \epsilon=h^2-P_{\kappa+2}/P_\kappa.
$$
所需差商单调与斜率界为
$$
 h_+>h_-,\qquad
 \frac{j_+-j_-}{h_+-h_-}<2h_+ .
\tag{6}
$$
第 4 节证明。由 (5)，$q=\omega_1D_-t^\kappa/(\omega_4D_+t^\kappa)\in(0,1)$，
$$
 h=\frac{h_+-q h_-}{1-q}>h_+,\quad
 \epsilon=\frac{\epsilon_+-q\epsilon_-}{1-q}
 +\frac{q(h_+-h_-)^2}{(1-q)^2}>\epsilon_+.
$$
最后一步用 (6) 等价的
$\epsilon_--\epsilon_+<(h_+-h_-)^2$。

由 [U15](U15-singular-exclusion.md) §4 的三点差商界（取其 $x,y,z$ 为 $t_2,t_3,t_4$），
$$
 h_+>t_4,\quad
 \epsilon_+\ge T_{\kappa-1}(t_4,t_3)^2>\max(B^2,C_0^2),
\quad
 T_r(v,u)=\frac{(v-u)(vu)^{r/2}}{v^r-u^r}.
\tag{7}
$$
这里使用了 (1) 及 $B,C_0$ 是两非对角格的 $T_\kappa(\alpha,\beta)$。

由 (4) 第一行，$h<h_*<b,c_1$。由 (1) 的端点顺序还需 $h_+>a,d$；这由 U15 §4 的 $h_+>L_{\kappa-1}(t_4,t_3)$ 和
$L_{\kappa-1}(t_4,t_3)>L_\kappa(t_4,t_3)>\max(a,d)$ 得到，其中 $L_r(v,u)=(v^{r+1}-u^{r+1})/(v^r-u^r)$ 在 $v>u>0$ 时随 $r$ 严格减小。由 (3) 得
$$
 (b-h)(c_1-h)<B C_0<\epsilon .
$$
但 (4) 第二行除以 $P_\kappa$ 得 $(h-b)(h-c_1)-\epsilon>0$，矛盾。

## 4. 证明差商比较 (6)

沿用 U16 §4 的广义 Vandermonde 正性、归一化行列式 $\mathcal Z=D/V$ 及 $\partial_i\partial_j\log\mathcal Z\le0$。这里 $D_n(\lambda;t)=\det(t_j^{\lambda_i})$，以下省略固定的节点。

三点比值
$$
 h(u,v,w)=D_3(0,1,\kappa+1;u,v,w)/D_3(0,1,\kappa;u,v,w)
$$
随每一递增节点严格增加。事实上，将变化的两节点在四点组中相邻放置，两个三阶行列式比值之差的交叉乘积，等于其余两节点的 $D_2(0,1)$ 乘全四点的 $D_4(0,1,\kappa,\kappa+1)$，符号严格正。这是模掉两固定列的二维行列式恒等式；变化的列在两式中跨过固定列数量相同。故 $h_+>h_-$。

对 $t_1,\dots,t_4$ 的四阶行列式最后两行减去在前两节点的线性插值，再用相邻差商，或直接用两相邻三阶子式的同一恒等式，得
$$
 \frac{j_+-j_-}{h_+-h_-}
 =\frac{D_4(0,1,\kappa,\kappa+2)}{D_4(0,1,\kappa,\kappa+1)} .
$$
将四阶行列式各列从右向左减去前列，沿常数行展开，每个剩余列按 $\log t$ 积分，所以上述比值等于下式在 $t_i<u_i<t_{i+1}$ 上的正权平均：
$$
 \frac{\kappa+2}{\kappa+1}
 \frac{D_3(1,\kappa,\kappa+2;u)}{D_3(1,\kappa,\kappa+1;u)}
 =
 \frac{\kappa+2}{\kappa+1}
 \frac{D_3(0,\kappa-1,\kappa+1;u)}{D_3(0,\kappa-1,\kappa;u)} .
$$
这里积分变量为 $\log u_i$，权是分母行列式归一化，所有固定导数常数已消掉。U16 §4 的归一化比值单调性，应用于把第二指数从 $1$ 提至 $\kappa-1$ 而最后指数从 $\kappa$ 增至 $\kappa+1$ 的比，给出该被平均量至多
$$
 \frac{\kappa+2}{\kappa+1}\cdot
 \frac{2(\kappa+1)/\kappa}{(\kappa+1)/(\kappa-1)}\,h(u_1,u_2,u_3)
 \ \le\ \frac{2(\kappa+2)(\kappa-1)}{\kappa(\kappa+1)}h_+ <2h_+ .
$$
这证明 (6)。

## 5. 非正投影：第三节点太小

现在设 $P_\kappa\le0$。由 (2)、(4) 得
$\mathcal P(t^\kappa(t-t_3))<0$。在 (5) 相消 $t-t_3$ 后，
$$
 \omega_4[t_2,t_4]t^\kappa<\omega_1[t_1,t_2]t^\kappa .
$$
于是 $\omega_1>\omega_4$，$\Pi<\delta^2$，且
$$
 \frac{\omega_4\Pi}{\delta^2-\Pi}
 =\frac{\omega_4(t_4-t_1)}{\omega_1-\omega_4}
 <\frac{[t_1,t_2]t^\kappa}{[t_1,t_2,t_4]t^\kappa}
 \le \frac{2t_2}{\kappa-1}.
\tag{8}
$$
最后一步由二阶差商单纯形积分：对 $f(t)=t^\kappa$，$f''$ 递增，故
$2[t_1,t_2,t_4] f\ge\int_0^1 f''((1-u)t_1+u t_2)\,du\ge(\kappa-1)[t_1,t_2]f/t_2$。首个不等式是把从线段向第三点 $t_4$ 的积分方向折回线段。

另一方面展开 $\omega_4$，取严格的部分和，得到
$$
 \frac{\omega_4\Pi}{\delta^2-\Pi}>
 z_2+z_3+\frac{z_3 z_4(z_1+z_2)}{\delta}
 > z_2+z_3+\frac{2 z_3^2}{a_0+z_2}.
$$
最后用 $\delta<z_i(a_0+z_i)$、$i=1,2$，及 $z_4>z_3$。记 $k_0=\kappa-1>1,\ v=z_2/a_0,\ u=z_3/a_0$。因 $t_2<a_0+z_2$，(8) 迫
$$
 k_0\left(u+v+\frac{2u^2}{1+v}\right)<2(1+v).
$$
因此 $u<2/k_0$。确实若 $u\ge2/k_0$，只需看 $1<k_0<2$（其余由前两项已矛盾）；但
$2k_0u^2/(1+v)>v\,2k_0u/(1+u)>v(2-k_0)$，因为 $2k_0u/(1+u)\ge4k_0/(k_0+2)>1$，仍不可能。

## 6. 三次式迫第三节点足够大

由 U21 §2，存在 $H<2z_3$，使
$$
 C(r)=k_0r^3-[(k_0-1)H+4a_0]r^2+
 [5a_0 H+(\kappa+4)D_0]r+[a_0-(\kappa+3)H]D_0,
 \qquad D_0=4\delta
$$
有三个根 $0<r_1<r_2<r_3<H$。对三个正数 $H-r_i$ 应用算术几何平均：
$$
 \frac{(a_0+H)(H^2+D_0)}{k_0}
 =\frac{C(H)}{k_0}
 \le \left(\frac{(2k_0+1)H-4a_0}{3 k_0}\right)^3.
$$
若 $H\le4a_0/k_0$，左侧大于 $(1+k_0/4)H^3/k_0$，右侧至多 $(k_0+1)^3 H^3/(27 k_0^3)$。因
$(k_0+1)^3\le k_0^3+7k_0^2<27 k_0^2(1+k_0/4)$，矛盾。故
$$
 2z_3>H>4a_0/k_0 .
$$
这与第 5 节的 $u<2/k_0$ 正相反，至此同号负乘积分支全部排除。
