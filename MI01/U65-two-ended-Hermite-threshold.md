# U65：四次至五次的双端伸缩与 Hermite 阈值

**范围。** 取 $4<q\le5,\ K=q-1$，相应原上界指数 $p=2q/K\in[5/2,8/3)$。以下给出任意 $c>0$ 的伸缩不等式 (10) 及其最小可用切势参数。负向伸缩只取端点 $-1$，即删除一行；不把它当作在该点可微的正定轨道。$q=4$ 的退化式另列。这是高指全局极值的必要条件及一般半正定矩阵的比较引理，**没有排尽两射线或得到新的完整指数**。经典，非 Lean。

## 1. 用零端抵消二阶矩平方

沿用 [U59 §1](U59-continuous-row-Hermite.md) 的 $\Gamma_R,L_R,L_\nu$ 记号，但改用上述 $q$。简记
$$
 \Gamma_R(x)=\operatorname{tr}(R^{1/2}(I+(x-1)P)R^{1/2})^q,\qquad
 L_R(b)=\frac{\Gamma_R(1+b)-\Gamma_R(1)-qb\operatorname{tr}PR^q}{qb^2},
$$
$R\succeq0$ 有限维，$P$ 为正交投影，$L_R(0)=\Gamma_R''(1)/(2q)$（在支撑微分）。对有限支撑概率分布 $\nu=\sum\nu_j\delta_{z_j}$，$z_j\ge0$，用 $B=\operatorname{diag}(z_j)$，$y_j=\sqrt{z_j\nu_j}$，$m_i=\int z^i d\nu$，将上式的伸缩阵换成 $B+b yy^*$、行质量换成 $m_q$ 得 $L_\nu(b)$。置实参数
$$
  c>0,\qquad a\ge c,\qquad
  J_R=L_R(c)-(1+a)L_R(0)+a L_R(-1)
$$
及同样的 $J_\nu$。在 $\operatorname{ran}P$ 上 $X=PRP$ 的任一正交谱基取各向量对 $R$ 的谱分布 $\nu_i$，有
$$
                 J_R\le\sum_i J_{\nu_i}.                              \tag{1}
$$
$J_\nu$ 对谱值 $q$ 次齐次，在固定 $m_1$ 上对概率权凹。

证明：令 $Y=PR^2P,\ Z=PR^3P$，均指行内压缩。$4<q<5$ 时用正常数乘
$$
 \int_0^\infty v^{q-1}
 [\log(1+z/v)-z/v+z^2/(2v^2)-z^3/(3v^3)+z^4/(4v^4)]\,dv=z^q/\mathrm{const}.
$$
此处只需括号的五阶零点、正性及伸缩。用行列式引理，记 $D=PR(R+vI)^{-1}P$，$0\preceq D\prec I$。取 $J_R$ 后，被积迹除公共正权外为
$$
 \operatorname{tr}\left[
 -\frac{(c-a)X^3}{3v^3}
 +\frac{(c-a)X^2Y+(c^2+a)X^4/4}{v^4}+f(D)\right],
$$
$$
 f(d)=\frac{\log(1+cd)-cd}{c^2}+\frac{1+a}{2}d^2
        +a(\log(1-d)+d).
$$
这里 $XZ+Y^2/2$ 的迹因权和零抵消。各组合在无穷端为 $O(v^{-5})$，可由原式对 $b=0$ 附近的冪级数逐次微分；零端对数至多 $O(1+|\log v|)$，因 $I-D\succeq vI/(\|R\|+v)$。有
$$
 f''(d)=1+a-(1+cd)^{-2}-a(1-d)^{-2}\le0,\qquad 0\le d<1,
$$
因为 $1+cd$ 与 $1-d$ 按 $1:a$ 配权的平均不超过一。故对角 Jensen 给 (1)；固定一次矩则剩余多项式均仿射，得凹性。$q=5$ 时直接展开
$$
 J_R=(c-a)\operatorname{tr}(X^2Z+XY^2)
          +(c^2+a)\operatorname{tr}X^3Y+(c^3-a)\operatorname{tr}X^5/5 .
$$
用 $\operatorname{tr}XY^2\ge\sum_i m_1(\nu_i)m_2(\nu_i)^2$ 和 $c-a\le0$，同得两结论。

## 2. 三个一阶变分和阈值

取二阶正定参考 $H$，谱为 $1,t$，$0<t<1$，第一行谱权 $\nu_*=\omega\delta_1+(1-\omega)\delta_t$，$0<\omega<1$。本节 $B,y,m_i$ 按 $\nu_*$ 取，$h=m_1,\ l=1+t-h$。对 $b=-1,0,c$ 记 $L_b^*=B+b yy^*$，以 $\lambda$ 遍历其谱，$w_{b,\lambda}=y^*E_{b,\lambda}y$，其中 $E$ 为谱投影。定义
$$
 g_b(z)=z\sum_\lambda w_{b,\lambda}[z,\lambda]X^K,\quad
 u_b=\sum_\lambda w_{b,\lambda}\lambda^{K-2},\quad
 a_*=\frac{u_c-u_0}{u_0-u_{-1}}.                                     \tag{2}
$$
方括号表示合流差商，$X$ 在差商中是自变量。$g_b$ 是 $L_\nu(b)$ 在 $\nu_*$ 的一阶变分；U59 §2 的推导仍成立，包括 $b=-1$：在任一固定扩大的有限支撑上，先对单纯形内点沿总质量不变的方向微分，$B-yy^*\succeq0$，$x_+^q$ 为 $C^1$，所得差商连续，沿线段积分即延伸至零权原子。$b=0$ 直接用 U59 的二重和。特别 $\lambda=0$ 不需逆矩阵。

有
$$
                          c<a_*\le c(2+c).                           \tag{3}
$$
确实写 $\eta=K-3\in(0,1)$ 时，$x^{1+\eta}$ 为 $x^2/(x+v)$ 对正测度
$d\mu(v)/v$ 的积分，$d\mu(v)=(\sin\pi\eta/\pi)v^\eta\,dv$。因
$$
 k(v)=y^*(B+vI)^{-1}y\in(0,1),\qquad y^*(L_b^*+vI)^{-1}y=k/(1+bk),
$$
$u_b$ 的一阶导是 $h^2-v^2 k^2/(1+bk)^2$ 对同一测度 $d\mu/v$ 的积分。被积函数非负（$v y^*(L_b^*+vI)^{-1}y\le h$）、随 $b$ 严增而凹；在 $[-1,c]$ 近零 $O(1)$、无穷端 $O(1/v)$ 一致，故 $u_b'$ 非负严增且凹。$q=5$ 直接有 $u_b'=2h(m_2+b h^2)$，性质相同。于是 $u_0>u_{-1}$；比较两段割线得下界。又在 $[-1,0]$ 有 $u_b'\ge(1+b)u_0'$，在 $[0,c]$ 有 $u_b'\le(1+b)u_0'$，积分即得上界。

唯一选取四个实数 $a_0,b_0,d_0,E$，使
$$
 \Pi_a(z)=a_0+b_0 z+d_0 z^K+E z^q+
                       (1+a)g_0(z)-g_c(z)-a g_{-1}(z)              \tag{4}
$$
在 $t,1$ 均为双零。唯一性同 U59 §3。**精确判据：** 当 $a\ge c$，
$$
          \Pi_a(z)\ge0\ \ (z\ge0)\quad\Longleftrightarrow\quad a_0\ge0.
                                                                          \tag{5}
$$
$a_0$ 关于 $a$ 仿射，且在 $c$ 处严格负、在 $a_*$ 处严格正；故其唯一零点 $a_{\min}\in(c,a_*)$ 是此范围内的最小可用参数。

## 3. 全半轴符号

先取 $4<q<5$。设
$$
 \psi(v)=v k(v)^2\left[\frac a{1-k(v)}-\frac c{1+c k(v)}\right]>0,\qquad
 C=(1+a)u_0-u_c-a u_{-1}.
$$
除仿射项外，
$$
 \Pi_a(z)\equiv d_0 z^K+E z^q + C z^2+
                          \int\psi(v)\frac{z^3}{z+v}\,d\mu(v).        \tag{6}
$$
这是因为 $g_b$ 除去 $h z^K+z\sum w_{b,\lambda}\lambda^{K-1}+u_b z^2$ 后为
$z^3\sum w_{b,\lambda}\lambda[z,\lambda]X^\eta$；其积分中
$\sum w_{b,\lambda}\lambda/(\lambda+v)=h-vk/(1+bk)$。$\psi$ 在零端有界、无穷端 $O(1/v)$，正紧区间求导可逐项进行。

若 $a_0\ge0$，对 $\Pi_a/z$ 作二阶导再乘 $z^{3-K}$。去掉仿射项后得
$$
      2a_0 z^{-K}+
       \int\psi(v)\frac{2v^2 z^{3-K}}{(z+v)^3}\,d\mu(v),
$$
在正轴上严格凸。说明所用符号原则：若 $f$ 在 $t,1$ 同时有双零且 $f''$ 乘某正函数后严格凸，则由 Rolle 在 $(t,1)$ 内至少两处为零，故恰两处，按正负正排列。由 $f'$ 在 $t,1$ 为零，外侧严格为正，内侧也为正（先递增后递减）；换成严格凹则反向。于是得 (5)，反向必要性在零点直接读出。

在 $a=c$，$C=-\int\psi\,d\mu$，由 (2) 中 $x^{1+\eta}$ 积分及 $x^2/(x+v)=x-vx/(x+v)$ 得（线性矩项恰消，$\psi=O(v^{-2})$ 于无穷端）。故 (6) 的后两项合为
$-\int v\psi z^2/(z+v)\,d\mu$。取 $\Pi_a'' z^{2-K}$ 去仿射项，严格凹，故 $\Pi_a(0)<0$；零端严格号因 $(0,t)$ 上 $\Pi_a$ 严增。在 $a=a_*$，$C=0$，相同二阶导去仿射项改为
$$
 2z^{3-K}\int\psi(v)\left(\frac1{z+v}+
                   \frac v{(z+v)^2}+\frac{v^2}{(z+v)^3}\right)d\mu(v),
$$
严格凸，故 $\Pi_a(0)>0$。

若 $q=5$，(6) 的积分改为 $(a-c)h^2 z^3$，$C=2(a-c)h m_2-(a+c^2)h^3$。在 $a=c$ 时 $C<0$，在 $a=a_*$ 时 $C=0$；$\Pi_a'' z^{-2}$ 由此分别严格凹和严格凸。对 $a>c$，$(\Pi_a/z)'' z^{-1}$ 去仿射项为 $2a_0 z^{-4}+2(a-c)h^2 z^{-1}$，仍给 (5)。还可显式写
$$
 a_{\min}=c+\frac{c(1+c) h^2}
               {2m_2-h^2+2t(1+t)h/(1+4t+t^2)} .                    \tag{7}
$$
确实 $a_0=0$ 时 $\Pi_a=E z(z-t)^2(z-1)^2$，分别比较三、二次项即得。

## 4. 从方向判据到全局极值

对任意 $a\ge a_{\min}$ 定义
$$
   u_*=(H^K)_{11},\qquad
   \beta=d_0/h,\qquad \sigma=(b_0-\beta u_*)/(q h^K),\qquad
   \mathcal E(\nu)=E m_q+\beta m_1 m_K+\sigma m_1^q-J_\nu .          \tag{8}
$$
其在 $\nu_*$ 的变分加常数即 (4)。因二次矩平方已消或为凹项，固定 $m_1=h$ 时 $\mathcal E$ 凸。由双零与齐次性，
$q\mathcal E(\nu_*)=\int z\Pi_a'(z)\,d\nu_*=0$。该式亦可直接对两个参考谱值共同伸缩求导：在谱变量 $z_j$ 的导数为 $\nu_j g_b'(z_j)$，由秩一矩阵的迹微分和差商求导，或由 §1 迹积分逐项微分得到；$b=-1$ 时沿正节点伸缩有 $1-k(v)\asymp v$ 于零端，而 $k$ 的节点导数为 $O(v)$，无端点奇异。故切平面给 $\mathcal E\ge0$，再以齐次性恢复任意 $m_1$，全零分布亦然。

设 $A\succeq0$ 满足 $\operatorname{tr}A^q=\operatorname{tr}H^q,\ \operatorname{tr}P A^q=\operatorname{tr}P H^q$。记
$$
  \Delta=\mathcal C(A)-\mathcal C(H),\qquad
  B_*=\tfrac12(\mathcal D_q(A)-\mathcal D_q(H)),\qquad
  \mathcal C(R)=\operatorname{tr}P R(I-P)R^K
$$
（$\mathcal D_q$ 如 [U04](U04-three-column-curvature.md)）。用 (1)、(8) 减去标量取等项，$\sum m_1 m_K=\operatorname{tr}P A^q-\mathcal C(A)$，且 $L_H(0)-L_A(0)=B_*$，从而
$$
 \frac{\Gamma_H(1+c)-\Gamma_A(1+c)}{qc^2}
 \ \ge\ (1+a)B_*+\beta\Delta
       +\sigma(h^q-\operatorname{tr}A_{11}^q)
       -\frac aq(l^q-\operatorname{tr}A_{22}^q).                    \tag{9}
$$
这是一般比较，无需 $A$ 可逆。

对 [G04](G04-global-extremal-pencils.md) 的严格上界最坏点，按 U59 §4 同比归一使 $H$ 的谱为 $1,t$，$A=(TT^*/\gamma)^{1/K}$，$Z=A/\gamma,\ m=\gamma^{-q},\ \zeta=1-m,\ D_i=H_{ii}^q-\operatorname{tr}Z_{ii}^q$。两条质量等式来自真实伸缩。故 $F=\Gamma_H-\Gamma_Z$ 满足
$$
 \boxed{\quad
 \frac{F(1+c)}{qc^2}
 \ge m[(1+a)B_*+\beta\Delta]+\sigma D_1-\frac aq D_2+
 \zeta\left[\frac{\Gamma_H(1+c)}{qc^2}-\sigma h^q+\frac aq l^q\right].
 \quad}                                                             \tag{10}
$$
当 $q=4$ 直接取 $a=c,\ \beta=0,\ \sigma=c(1+c)/4$，因 $J_R=c(1+c)\operatorname{tr}X^4/4$，(9)–(10) 均给等号。特别此式与 U56 的四次双端展开同向。

在两列匹配点仍能用 [U49 §4](U49-upper-near-three.md) 同一三角测试给 $F(1+c)\le\theta D_2$，且 $D_2\le q l^K\Delta/(H^K)_{22}$。若另有 [L19](L19-two-channel-support.md) 所需的三分幂比较，可得 $B_*\ge\tau\Delta$；这里只陈明条件，**没有假设该比较在整个参数域成立**。即使已有此比较，$\beta,\sigma$ 和两个端点亏量的组合仍需控制，不能从 $\Pi_a\ge0$ 直接判定两列矛盾。
