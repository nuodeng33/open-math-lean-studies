# U46：二维三射线的总谱简单性与一标量 Schur 检验

**范围。** 完全沿用 [U42](U42-lorentz-index.md) 的严格全局极值、实规范和三射线条件，$2<p<3$。本篇把它的负指数限制等价地改写为关于 $b=M b_0>0$ 的一个**仿射不等式**，再给出由形状矩得到的同一标量的半正定约束。允许零谱与单个缺格。不是所有候选均已排除，经典推导，未 Lean。

## 1. 总谱必简单

记 $F,D,\widehat U,\widehat V,J,\mathcal E$ 如 U42 §§1–2，$\chi(t)=\det(tI-\Theta),\ w(t)=w(t,0)=(t^2,t,1)^T$。为简便记 $U=\widehat U,\ V=\widehat V$，故 $[U,U]=[V,V]=1$。由 [U45](U45-two-color-deficit.md) §3，$U,V$ 线性无关。U42 §4 给出线性坐标
$$
 E\longmapsto G=dF[E],\quad G_{11}=0,\qquad 2dD[E]=U^T G V .
$$
前一映射在八维 $\mathcal E$ 到所有 $G_{11}=0$ 的实矩阵之间为同构。于是 $d\chi[E](t)=w(t)^T G w(t)$ 可任取次数不超过三的实多项式。若 $\Theta$ 有重根 $\theta$，则 $\theta I-\Theta$ 的伴随矩阵为零，所有 $d\chi[E]$ 在 $\theta$ 取零，矛盾。

## 2. 同维的精确坐标

把四个谱值记为 $\theta_i$，写
$$
 \chi_i(t)=\chi(t)/(t-\theta_i),\qquad
 d\chi[E](t)=-\sum_i e_i\chi_i(t).
$$
$e_i$ 正是 U42 (1) 的谱基对角元。记
$$
 \mathcal W=U^\perp\oplus V^\perp,\qquad
 \mathfrak B=\left.
 \begin{pmatrix}-2D J&F\\ F^T&-2D J\end{pmatrix}
 \right|_{\mathcal W}.
$$
正交补依 $J$，$\mathfrak B$ 指限制后的双线性型，即 U42 §5 的 $\mathcal B_F$ **乘二**，签名 $(3+,1-)$。下文协向量作用按通常对偶配对。令
$$
 \eta_E(r,s')=r^T G V+U^T G s'\quad ((r,s')\in\mathcal W),
 \qquad \ell=(V-\alpha U,\ \alpha V-U),\quad \alpha=[U,V].
$$
定义三次以下多项式的线性泛函 $\Lambda$：对 $w(t)^T G w(t)=f(t)$ 取
$$
 \Lambda(f)=V^T G V-U^T G U .
$$
它与选取无关，因为若 $f=0$，则 $G$ 是 $J$ 的倍数加反对称阵。显式地，设 $H=VV^T-UU^T$，对 $1,t,t^2,t^3$ 的值分别为 $H_{33},H_{23},H_{13},H_{12}$（$H_{13}=H_{22}$）。置 $d_i=-\Lambda(\chi_i)$。

映射 $E\mapsto(e,\eta_E)$ 的像恰好是
$$
 \boxed{\quad \eta_E(\ell)=d^T e.\quad} \tag{1}
$$
该式直接代入即得。为证只有这一条关系，若 $e=0$，则 $G=zJ+C$，$C$ 反对称。若 $\eta_E=0$，则 $GV=hJU,\ G^TU=hJV$，其中 $h=U^TGV$；再左乘 $V^T$ 于前式，得 $z=h\alpha$。于是 $C$ 在 $U,V$ 上的作用皆由 $h$ 决定；因为两向量独立且非零三阶反对称阵的核仅一维，这已唯一决定 $C$。故核至多一维。又 $\ell\ne0$，八维目标空间的 (1) 是真超平面，所以像正好七维。

令 $\mathscr R$ 如 U42 (3)。虚拟轴边界的二阶项有**无分母退化**的表示
$$
 d^2\mathscr R_\Theta[E,E]=b_0\,\eta_E^T\mathfrak B^{-1}\eta_E .
 \tag{2}
$$
这里逆型按任意基取限制矩阵再求逆。事实上沿中心变动 $E$ 让两个单位虚拟轴也随中心变化，记导数 $(\dot U,\dot V)\in\mathcal W$。微分 $FV=2D J U,\ F^TU=2D J V$ 并分别与 $\mathcal W$ 两分量配对，即得
$\mathfrak B(\dot U,\dot V)=-\eta_E$。再微分 $U^TdF[E]V=2dD[E]$；因 U42 (3) 在计算残差二阶项时要把两轴冻结在中心，所得即
$d^2\mathscr R_\Theta[E,E]/b_0=-\eta_E(\dot U,\dot V)$。以上仅用 $N>0$，不需 $uv\ne0$。

## 3. 谱核的精确惯性

令 $f_i=\theta_i^\kappa$，
$$
 \mathcal V=\{e\in\mathbb R^4:f^T e=0\},\qquad
 W=\left.([\theta_i,\theta_j]_t t^\kappa)_{ij}\right|_{\mathcal V}.
$$
对全部四点互异的非负谱及全部 $\kappa>2$，$W$ 非退化，签名 $(2+,1-)$。证明：若在限制型的核中有 $e$，则存在 $a$ 使未限制差商阵乘 $e$ 等于 $af$。记
$$
 P(t)=\sum_i e_i\chi_i(t),\qquad Q_0(t)=\sum_i e_i\theta_i^\kappa\chi_i(t).
$$
由 $f^T e=0$，$\deg Q_0\le2$。函数
$$
 T(t)=t^\kappa(P(t)-a\chi(t))-Q_0(t)
$$
在每个 $\theta_i$ 都至少二重消失：除以 $\chi(t)$ 后正是
$\sum_i e_i[t,\theta_i]_z z^\kappa-a t^\kappa$，在那里连续取零。正节点四个时，$T$ 是指数
$0,1,2,\kappa,\ldots,\kappa+4$ 的八个互异幂函数的线性组合。非零组合在正半轴至多有七个零点，计重数（除去最低次幂再求导，用 Rolle 归纳），故只能恒零。若有一个节点为零，则 $Q_0$ 的常数和一次项都为零；除去 $t^2$ 后只剩六个互异幂，另三个正节点贡献至少六个零点，仍只能恒零。于是 $P=a\chi$，次数迫 $a=0$，再得 $e=0$。对固定四点，签名由连续性不随 $\kappa>2$ 改变（超平面亦连续）。在 $\kappa=3$，二次型是 $2m_0m_2+m_1^2$，$m_j=\sum_i e_i\theta_i^j$，而 $m_3=0$，由 Vandermonde 知所言。

## 4. 一标量检验

以 $d_{\mathcal V}$ 表示 $e\mapsto d^T e$ 在 $\mathcal V$ 的限制。则 U42 的负指数约束等价于
$$
 \boxed{\qquad b\,d_{\mathcal V}^T W^{-1}d_{\mathcal V}
         +\mathfrak B(\ell,\ell)\ \le 0,\qquad b=M b_0>0 .\qquad} \tag{3}
$$
事实上将 U42 (1) 乘 $M$ 后，$\operatorname{tr}QE=0$ 正是 $e\in\mathcal V$。依 (1)(2)，去掉一维核后其限制为
$$
 W(e,e)+b\,\eta^T\mathfrak B^{-1}\eta
 \quad\text{在}\quad d^T e-\eta(\ell)=0 .
$$
未加这条方程时签名为 $(5+,2-)$。对非退化型限制到一个超平面，若法协向量的逆型值为正，去掉一个正方向；若为负，去掉一个负方向；若为零，则取其对偶零向量配一条伴随零向量形成双曲平面，限制后该平面只留一条零线，负指数同样少一。故负指数至多一恰对应逆型值非正，乘 $b$ 即 (3)。特别地这两个系数不能同时非负而至少一个正。

## 5. 同一标量的形状矩约束

令
$$
 H(b)=[\theta_1,\ldots,\theta_4]_t\,t^\kappa w(t)w(t)^T+bUV^T,\qquad
 \lambda=\sqrt{1-q^{-2}},\quad
 R(z)=\begin{pmatrix} z_1&\lambda z_2\\\lambda z_2&z_3\end{pmatrix}.
$$
定义线性变换 $\mathscr T(zw^T)=R(z)\otimes R(w)$，按矩阵基线性延拓到所有三阶阵。则
$$
 \boxed{\quad \mathscr T(H(b))\succeq0,\qquad
 H(b)_{22}\ge q^2 b,\qquad
 H(b)_{23}>x_1 H(b)_{33},\quad H(b)_{32}>y_1 H(b)_{33}.\quad} \tag{4}
$$
U35 换第二坐标符号后给 $H(b)=M\sum h_j w_{1j} w_{2j}^T$，同 U42 记号。每个有正范数的块，
$\tau/\ell=\sinh((s-1)t)/\sinh(st)\le(s-1)/s=1/q$（$t$ 为奇异值比负对数）。所以 $R(w(\ell,\tau))$ 的行列式为 $\ell^2/q^2-\tau^2\ge0$，矩阵半正定；纯轴的占位 $R(e)$ 也半正定。正权乘积求和给第一式。混合列 $\ell_1\ell_2\ge q^2\tau_1\tau_2$，且 U34 §2 的 $\ell_1>x_1,\ \ell_2>y_1$，纯列不贡献这些位置，得余式。

还有一个非线性下界，可附加在同一标量上：
$$
 b\ \ge\ \frac{(x_2 y_2)^{\kappa/2}}{\kappa^2}
       H(b)_{33}^{\kappa/2}\,H(b)_{22}^{1-\kappa/2}. \tag{5}
$$
对任一混合列，用 G06 的尺度转回 $\Theta$，记 $X+L$ 的两特征值 $a\ge d>x_2$，其中 $L\succ0$ 为该尺度下的图矩阵。U34 (1) 或 G06 (4) 给 $\rho=(d/a)^{\kappa/2}$，$\ell-\tau\rho=a,\ \ell-\tau/\rho=d$。所以
$\tau=(ad)^{\kappa/2}(a-d)/(a^\kappa-d^\kappa)$，重合时取连续值。用均值定理及 $a\le\ell$ 得
$\tau\ge \kappa^{-1}x_2^{\kappa/2}\ell^{1-\kappa/2}$。另一行同理。乘两式，再对权 $M h_j$（限混合列）和凸函数 $z^{1-\kappa/2}$ 用 Jensen，即为 (5)。

**边界。** 这些是由同一总谱、两个行块和一个正标量构造的必要条件。未证明 (3)–(5) 对每个剩余 $\Theta$ 都互相矛盾，也没有将其作为任意输入的充分判定。
