# U52：在 $p=8/3$ 的全角显式谱窗

**定理。** 固定任意有限两行输出上限，并允许任意有限列数和相容矩形输入。考察 [G04](G04-global-extremal-pencils.md) 的严格全局极大值 $\gamma>1$，在 $p=8/3$ 取
$$
 s=4/3,\quad q=p/(p-2)=4,\quad S=C_p(T)C_p(T)^T,\quad
 X=TT^*/\gamma,\quad A=X^{1/3},\quad B=S^{1/3}.
$$
若极值有三条独立标量列外积，或有两列且 [U07](U07-two-column-curvature.md) 的失配满足 $|g_{\rm mis}|\le S_{12}$，则必有
$$
 \boxed{\qquad t:=\lambda_{\min}(B)/\lambda_{\max}(B)<17/25,
   \qquad \lambda_{\min}(S)/\lambda_{\max}(S)<4913/15625.\qquad}
$$
**无角度限制**，包含失配等号和阈值等号的排除。这是极值必要条件，不是该谱窗内所有输入的直接比较，也未处理大失配的两列。经典证明附有理符号证书，非 Lean。

## 1. 改用二次矩谱基

严格极值保证 $S\succ0,\ S_{12}>0$。取 $P$ 为较短行投影，等长任选。按 [U04](U04-three-column-curvature.md) 和 [U51](U51-wigner-yanase-support.md) (2)–(3)，
$$
 \operatorname{tr}X^s=\operatorname{tr}S^s,\quad M:=\operatorname{tr}PX^s=\operatorname{tr}PS^s,
 \qquad \mathcal D_s(X)\ge\mathcal D_s(S),\qquad \mathcal W(A)\le\mathcal W(B).
$$
换行不影响两个曲率和斜信息。两行各有 $\|P_i X P_i\|_s< S_{ii}$，由逐列三角及 $\gamma>1$。可把 $X,S$ 同除以 $\lambda_{\max}(S)$ 并重定义 $A,B,M$，使 $S$ 的谱为 $1,t^3$。其在 $P$ 上的谱分布是 $\nu_0=w\delta_1+(1-w)\delta_{t^3}$，$0<w\le1/2$。

沿用 [R02](R02-compression-potentials.md) §§1、3 的 $U_\pm,V_\pm$，此处 $\alpha=1/3$。设 $H_G(x,y)=xy(x^{1/3}-y^{1/3})/(x-y)$，作连续延拓。对 $\lambda>0$ 定义
$$
 K(x,y)=H_G(x,y)-\lambda (xy)^{2/3},\qquad
 \mathcal T(X)=\sum_{ij}|P_{ij}|^2 K(x_i,x_j)
 =(\tfrac13-\lambda)M-\mathcal D_s(X)+\lambda\mathcal W(A),
$$
其中 $x_i$ 是 $X$ 谱值。因此对 $\delta\in\mathbb R,\ \mu\ge0$，
$$
 \mathcal T(X)+\delta M+\mu U_\pm(X)
       \ \le\ \mathcal T(S)+\delta M+\mu U_\pm(S).                    \tag{1}
$$
在 $\operatorname{ran}P$ 取 $P X^{2/3}P$ 的单位正交谱基 $e_j$，记 $\nu_j$ 为 $X$ 在其上的谱分布。异向量项的负核为零；$H_G$ 为正定核，因为它是 $(x/(x+u))(y/(y+u))$ 对 $\sin(\pi/3)u^{1/3}du/\pi$ 的积分。故 (1) 左侧不小于 $\sum_j\mathcal E(\nu_j)$，右侧恰为 $\mathcal E(\nu_0)$，其中
$$
 \mathcal E(\nu)=\iint K\,d\nu\,d\nu+\delta m_s(\nu)+\mu V_\pm(\nu).
$$
这里 $m_j=\int x^j\,d\nu$；$U_-$ 的压缩迹用对角 Jensen，$U_+$ 用 R02 (7) 再取对角，二者下界适用于任意所选基。

对非全零的 $\nu$ 按同次性伸缩到 $m_{2/3}(\nu)=m_{2/3}(\nu_0)=:M_2$。此时 $\nu-\nu_0$ 的负二次核也为零。由 $V_\pm$ 凸性及 R02 (9) 的导数，只需使下式对所有 $z\ge0$ 非负，并且只在 $1,t$ 取零：
$$
 \begin{aligned}
 L_y(z)&=z^2+yz+y^2,\qquad G_y(z)=z^3/L_y(z),\\
 D&=w+(1-w)t^3,\quad \ell^3=1+t^3-D,\quad b=t^3/\ell^3,\quad C=D-b\ge0,\\
 Z_-(z)&=sD^{1/3}z^3,\qquad Z_+(z)=s(bz+C G_\ell(z)),\\
 \Pi(z)&=2wG_1(z)+2(1-w)t^3G_t(z)-2\lambda M_2 z^2+\delta z^4+\mu Z_\pm(z)+E .
 \end{aligned}                                                       \tag{2}
$$
这是以 $x=z^3$ 写的一阶变分加常数。两处双零保证沿伸缩求导为零，故 $s\mathcal E(\nu_0)=0$。展开差及一阶凸性得 $\mathcal E(\nu)\ge\int\Pi(x^{1/3})\,d\nu(x)\ge0$；等号时二次矩已固定，故只可能为 $\nu_0$。撤销伸缩，(1) 迫所有 $\nu_j$ 都是 $\nu_0$ 伸缩 $\xi_j\ge0$ 倍（含全零），且由 $M$ 知 $\sum_j\xi_j^s=1$。于是
$$
 U_-(X)\ge\sum_j(\xi_j D)^s=D^s=U_-(S),
$$
与严格行压缩矛盾。无论 $\mu$ 是否为零、斜信息是否严格，此收尾均成立。

## 2. Hermite 系数与有理证书

以下反设 $a:=17/25\le t<1$。对函数 $f$ 唯一选取 $A_f,B_f,C_f,E_f$，使
$$
 f(z)+A_fz^2+B_fz^3+C_fz^4+E_f=(z-1)^2(z-t)^2\Psi_f(z).
 \tag{3}
$$
即两节点的值和导数均为零；唯一性因右侧四次多项式因子的一次项不为零。以下列出所需的全部代数符号；[check_U52.py](check_U52.py) 逐式检验，不用浮点或网格。

* $f_0=2wG_1+2(1-w)t^3G_t$。有 $A_0<0,\ \Psi_0(z)>0$，且
$$
 B_0=\frac{2(t-1)(2t^2+3t+2)((1+t^2)w-t^2)}{3(1+t+t^2)^2}.
$$
当 $w\ge w_c=t^2/(1+t^2)$ 时，更有 $\Psi_0(z)>1/24$。
* $f(z)=z$（下标 $*$）有 $A_*<0,\ B_*=1/t,\ \Psi_*=-1/(2t(1+t))$。
* $f=G_y,\ t\le y\le1$（下标 $y$）有 $A_y<0,\ \Psi_y(z)>0,\ |B_y|<1$。

精确验算方式：对 $f_0$ 将 (3) 乘 $L_1L_t$，所得四次分子 $Q_0$ 的系数及 $-A_0$ 对 $w$ 都仿射。在 $w=0,w_c,1/2$ 验 $-A_0$ 及 $Q_0$ 各系数为正，后两点对 $Q_0-L_1L_t/24$ 验同样正性。代入 $t=(a+u)/(1+u)$，每个待验量约分后的分子分母均有正常数及非负系数。对 $G_y$ 的 $-A_y$ 与 $L_y\Psi_y$ 各系数，代入 $y=t+v,\ t=a+u$ 同样成立。最后
$$
 B_y=\frac{(t-y^2)(3t^2y^2+2t^2y+t^2+2ty^3+5ty^2+2ty+y^4+2y^3+3y^2)}
 {(t^2+ty+y^2)^2(y^2+y+1)^2},
$$
故 $|B_y|\le 21(1-a)/(3a^2(1+a+a^2))^2<1$。

## 3. 两侧拼接

若 $w\le w_c$，取负号，$\mu=B_0/(sD^{1/3})\ge0$，$\lambda=-A_0/(2M_2)>0,\ \delta=C_0,\ E=E_0$，则 (2) 立即由 (3) 给出。

若 $w>w_c$，取正号。因 $\ell\in[t,1]$ 且
$$
 0\le t C/b=w(1-w)(1-t^3)^2/t^2\le(1-a^3)^2/(4a^2)<1/3,
$$
可取
$$
 \theta=\frac{-B_0}{b/t+C B_\ell}>0,\qquad \mu=\theta/s,\qquad
 f=f_0+\theta(bz+C G_\ell).
$$
则 $B_f=0,\ A_f<0$，取 $\lambda=-A_f/(2M_2),\ \delta=C_f,\ E=E_f$。又
$$
 \frac{\theta b}{2t(1+t)}
 \le\frac{3|B_0|}{4(1+t)}
 \le\frac{(1-t)^2(2t^2+3t+2)}{4(1+t+t^2)^2}
 \le\frac{7(1-a)^2}{4(1+a+a^2)^2}<\frac1{24},
$$
故 $\Psi_f=\Psi_0-\theta b/(2t(1+t))+\theta C\Psi_\ell>0$。两区均证明所需的严格切势，定理成立。

证书复现：在本目录运行 `python3 -I check_U52.py`（Python 3 + SymPy 1.14，保持断言启用），两段精确检查均应通过。
