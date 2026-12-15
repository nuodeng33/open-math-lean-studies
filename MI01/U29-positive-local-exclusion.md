# U29：正定局部支的角求和与两条割线，排除 $n=0$

**范围。** 在 [U27](U27-local-inertia.md)、[U28](U28-inertia-transfer.md) 的退化投影条件下，本篇排除 $n=0$，亦即 $c>0,m=1$。这里 $n$ 是单行局部 $Z$ 负点数，**不是块阶**。仍仅为 $2<p<3$、两正混合列、四格可逆二阶块、上界全局严格违例极值的经典排除，未 Lean。不排除 $n=1,2$。

## 1. 角求和把全局四点严格排好

反设 $n=0$。全局 $z_1<0<z_2<z_3<z_4$，记 $t_i=\theta(z_i)$，$\theta(z)=a_0+z+c/z$。依 U20 的颜色交错及 U28 (4)，每格两个 $Z$ 点 $0<r<s$ 满足 $rs>c$，且
$$
 r_{\mathcal D}<z_2<r_{\mathcal O}<z_3<s_{\mathcal D}<z_4<s_{\mathcal O},
 \qquad
 \alpha=\theta(s)>\beta=\theta(r) .
\tag{1}
$$
此处 $\mathcal D,\mathcal O$ 分别为对角、非对角两格，序关系按任意相应格成立。$s>\sqrt c$，所以 $\alpha_{\mathcal D}<t_4<\alpha_{\mathcal O}$。

U27 (4) 给每格
$$
 \frac{\kappa}{2}\log\frac{\theta(s)}{\theta(r)}
 = q(l_i;r,s)+q(l'_j;r,s),\qquad
 q(h;r,s)=\frac12\log\frac{s(h-r)}{r(s-h)}.
$$
对固定 $r<h<s$ 中的 $h$，$q$ 随 $r,s$ 都严格递减，由 $(h/r-1)/(1-h/s)$ 即见。在同一行用 $l_i$ 比较两格，在同一列用 $l'_j$ 比较两格；同一个 $h$ 处于所比较的两个开区间内。合计得
$$
 \sum_{\mathcal D}\log(\alpha/\beta)>
 \sum_{\mathcal O}\log(\alpha/\beta).
$$
因为每个非对角 $\alpha$ 都比每个对角 $\alpha$ 大，故
$\sum_{\mathcal O}\log\beta>\sum_{\mathcal D}\log\beta$。可选一个非对角格 $o$ 和一个对角格 $d_0$ 使 $\beta_o>\beta_{d_0}$。由
$$
 \theta(r_o)-\theta(r_{d_0})
 =(r_o-r_{d_0})\left(1-\frac{c}{r_or_{d_0}}\right)
$$
得 $r_o r_{d_0}>c$，进而 $z_2z_3>c,\ z_2 r_o>c$。于是
$$
 t_1<t_2<t_3<t_4,\qquad
 t_2<\beta_o<t_3,\qquad \beta_{d_0}<t_3 .
\tag{2}
$$
这里 $t_1$ 最小、$t_4$ 最大由 U28 §3，其余用刚才的差式及 $r_o>\sqrt c$。另一非对角格也有 $\beta<t_3$，因为 $z_2<r<z_3$ 且在正轴上 $\theta$ 严格凸、$t_2<t_3$。不需要两格都满足 $\beta>t_2$。

## 2. 不除以 $L$ 的两对投影恒等式

写
$$
 \ell=\begin{pmatrix}a&b\\c_1&d\end{pmatrix},\qquad
 \tau=\begin{pmatrix}A&B\\ C_0&D\end{pmatrix},\quad u=b-a,\quad v=c_1-d.
$$
沿用 U28 §4 的泛函
$$
 \mathcal P(f)=[z_1,z_2,z_3,z_4]\,z f(\theta(z)),\qquad P_q=\mathcal P(t^q).
$$
其四权严格为 $+,+,-,+$（四节点互异且非零），$P_\kappa,P_{-\kappa}>0$。对任一相对格对，简写本对 $\ell$ 为 $\xi,\zeta$，本对 $\tau$ 为 $X,Y$。有
$$
 \mathcal P(t^\kappa(t-\xi)(t-\zeta))=
 -XY M^2(\det T) P_{-\kappa}>0 .
\tag{3}
$$
最后用 $\det T<0$，因 $m=1$。这里未假设 $L=b+c_1-a-d\ne0$，故补直接核验。

沿用 U16 的 $P_i,U_j,\mu_i=\det P_i,\nu_j=\det U_j$（本节 $\mu_i$ 非传递系数）、$\Delta=\operatorname{diag}(x_1,x_2)$，取
$$
 H_D=(G-aT)(G-dT)^T,\qquad H_O=(G-bT)(G-c_1 T)^T.
$$
对 $r\ne s$，将 $P_1^T (H_D)_{12}P_2$ 的 $rs$ 元除以 $\mu_1\mu_2$，得
$$
 -A v\nu_1 m_2-AC_0\nu_1 n_1
 -D u\nu_2 x_s m_1-BD\nu_2 x_s n_2
 =-AD(\nu_1 n_2+x_s\nu_2 n_1).
$$
同一计算在 $H_O$ 上给
$$
 C_0 u\nu_1 m_1-AC_0\nu_1 n_1
 +B v\nu_2 x_s m_2-BD\nu_2 x_s n_2
 =-BC_0(\nu_1 n_2+x_s\nu_2 n_1).
$$
左式直接将 $G_{ij}=\ell_{ij}T_{ij}-\tau_{ij}T_{ij}^{\sharp}$ 代入，例如 $H_D$ 的交叉块是
$-A T_{11}^\sharp(v T_{21}-C_0 T_{21}^\sharp)^T-D(u T_{12}-B T_{12}^\sharp)(T_{22}^\sharp)^T$；右式用 U10 的 $u m_1=A n_1-B n_2,\ v m_2=-C_0n_1+D n_2$。

由 U16 (3)，这正是对应逆 Gram 投影乘 $-XY\det T$。如 U22 §2，退化分支有 $\Phi(f)=\mathcal P(f)\Phi(Z^2)$，理由是 $1,z,1/z$ 在核内，将 $zf$ 三次插值即可。首个分量 $\Phi(Z^2)_1=k\lambda_2\ne0$，由 U20 的非零传递。用 $Q=\Theta^\kappa/M$、$Q^{-1}=M\Theta^{-\kappa}$ 消去此非零分量便得 (3)。这一步不将 U22 对同号单支的符号结论移用到本支。

## 3. 第一条割线：曲率和位置

令
$$
 h=P_{\kappa+1}/P_\kappa,\qquad
 e^2=h^2-P_{\kappa+2}/P_\kappa,\qquad
 L_k(v,u)=\frac{v^{k+1}-u^{k+1}}{v^k-u^k},\quad
 T_k(v,u)=\frac{(v-u)(uv)^{k/2}}{v^k-u^k}.
$$
对本格有 $\ell=L_\kappa(\alpha,\beta),\ \tau=T_\kappa(\alpha,\beta)$。置
$$
 \nu=L_{\kappa-1}(t_4,t_3)>t_4,\qquad \rho=T_{\kappa-1}(t_4,t_3).
$$
函数 $p(t)=t^{\kappa-1}(\nu-t)$ 在 $t_3,t_4$ 同取正值 $K$，而 $p(t_1),p(t_2)<K$，因为 $p$ 在正区间 $(0,\nu)$ 严格先增后减。故 $\mathcal P(t p(t))<0$（与 $Kt$ 比较），即 $h>\nu$。

并有 $\rho^2=(\nu-t_3)(\nu-t_4)$。函数
$$
 F(t)=t^\kappa\big((\nu-t)^2-\rho^2\big)
$$
在 $t_3,t_4$ 与直线 $K(2t_3t_4-(t_3+t_4)t)$ 相同；在 $0<t<t_3$ 严格低于该直线，因为
$$
 \frac{F(t)}{t p(t)}
 =t_3+t_4-2t-\frac{(t_3-t)(t_4-t)}{\nu-t},
$$
从而
$$
 F(t)< K t(t_3+t_4-2t)
 =K\big[2t_3t_4-(t_3+t_4)t-2(t_3-t)(t_4-t)\big] .
$$
这里 $0<p(t)<K$ 且 $t_3+t_4-2t>0$。由前两个权严格正、泛函消去直线，有 $\mathcal P(F)<0$，即
$$
 e^2>(h-\nu)^2+\rho^2>\max(B^2,C_0^2).
\tag{4}
$$
末步用 [U15](U15-singular-exclusion.md) §4.3 的二点界，因两非对角 $\alpha>t_4,\ \beta<t_3$。具体地，$v=\frac12\log(t_4/t_3)$、$u_*=\frac12\log(\alpha/\beta)>v$ 时，
$$
 T_\kappa(\alpha,\beta)
 =\beta e^{u_*}\frac{\sinh u_*}{\sinh(\kappa u_*)}
 <\beta\frac{\sinh u_*}{\sinh((\kappa-1)u_*)}
 <t_3 e^v\frac{\sinh v}{\sinh((\kappa-1)v)}=\rho.
$$
这里只用了 $\sinh(\kappa u_*)>e^{u_*}\sinh((\kappa-1)u_*)$ 和 $x\coth x$ 递增。没有把 $T_\kappa$ 误当成随较大端点单调的函数。

## 4. 第二条割线迫两对分居 $h$ 两侧

由 (3) 除以 $P_\kappa$，每对都满足
$$
 (h-\xi)(h-\zeta)>e^2>0 .
\tag{5}
$$
由 (2) 所选对角格 $d_0$ 的 $\beta<t_3,\ \alpha<t_4$，故
$$
 \ell_{d_0}<L_\kappa(t_4,t_3)<L_{\kappa-1}(t_4,t_3)=\nu<h .
$$
这里 $L_k$ 随两端均严格递增（U14 §1 的加权平均），随 $k$ 严格递减可直接通分。于是 (5) 迫 $a,d<h$。

假设 $b,c_1$ 也都低于 $h$。取 (2) 所选非对角格的 $\ell_o$，将另一个非对角系数写作 $b_*$，则
$$
 \ell_o\ge\lambda:=L_\kappa(t_4,t_2),\qquad t_4<b_*<h .
$$
实际上第一式严格；即使只用 $\beta_o\ge t_2$ 也足够。置 $p_*(t)=t^\kappa(\lambda-t)$，它在 $t_2,t_4$ 同取正值 $K_*$，在 $t_1$ 严格更低，$t_3$ 严格更高。因 $b_*-t_i>0$ 且泛函权为 $+,+,-,+$，与 $K_*(b_*-t)$ 比较得
$$
 \mathcal P(p_*(t)(b_*-t))<0 .
$$
将 $\lambda$ 换成 $\ell_o$，泛函值再增加 $(\ell_o-\lambda)P_\kappa(b_*-h)\le0$，与 (3) 矛盾。因此 (5) 只能给 $b,c_1>h$。

## 5. 反向核矛盾

由 U27 §3，可取 $m_i>0,\ n'_j=-n_j>0$。在 $a,d<h<b,c_1$ 的次序下，U10 核等式给
$$
 \begin{aligned}
 0<(b-a)m_1&=B n'_2-A n'_1<B n'_2,&
 0<(b-d)n'_2&=B m_1-D m_2<B m_1,\\
 0<(c_1-d)m_2&=C_0 n'_1-D n'_2<C_0 n'_1,&
 0<(c_1-a)n'_1&=C_0 m_2-A m_1<C_0 m_2 .
 \end{aligned}
$$
分组相乘，得
$$
 (b-h)^2<(b-a)(b-d)<B^2,\qquad
 (c_1-h)^2<(c_1-a)(c_1-d)<C_0^2.
$$
所以 $(b-h)(c_1-h)<BC_0<e^2$，与 (5) 矛盾。至此排除 $n=0$。结合 U27、U28，尚待处理 $n=1$ 的两种符号和 $n=2$ 的 $c<0,m=2$。
