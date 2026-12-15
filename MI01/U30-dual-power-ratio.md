# U30：末轴惯性与双侧幂比，排除全部负行列式

**范围。** 沿用 [U27](U27-local-inertia.md) 至 [U29](U29-positive-local-exclusion.md) 的上界严格违例全局极值：$2<p<3$，两正混合列，四个可逆二阶块，$C>0,\det C>0$。本篇排除余下的 $n=1,c<0,m=1$，由此在这些条件下必有 $\det T>0$。仍未排除 $m=2$ 的两支；仅经典证明，未 Lean。不使用退回的 U25。

## 1. 在两条末轴上读出惯性

反设 $n=1,c<0,m=1$。由 U20、U27，
$$
 z_1<0<z_2<z_3<z_4,\quad t_i=\theta(z_i),\quad
 \theta(z)=a_0+z+c/z,\quad t_2<t_3<t_4 .
$$
局部 Euler 谱 $\alpha>\beta$ 满足
$$
 \beta_{\mathcal D}>t_1,\quad t_3<\alpha_{\mathcal D}<t_4,
 \qquad t_2<\beta_{\mathcal O}<t_3<t_4<\alpha_{\mathcal O}.
\tag{1}
$$
确实 $\theta$ 在两个支上各自严格递增；对角格的两点为一负一正，正点对应较大谱值由 U27 (5)；非对角格两点均正。

设 $q_i=P_i e_2,\ p_i=P_i e_1$ 嵌入相应块行。由 U20 的 $Zq_i=\lambda_i p_i$ 和 U27 的 $l_i>0$，
$$
 q_i^T Z q_i>0,\qquad
 \frac{q_i^T Z\Theta_L q_i}{q_i^T Z q_i}
 =\frac{p_i^T\Theta_L q_i}{p_i^T q_i}
 =\ell_{ii}+\tau_{ii}n_i/m_i=E_i>\ell_{ii}>\alpha_{ii}>t_3 .
$$
第三个表达由 U10 §3 的合同非对角元得出，$m_i\ne0$；$E_i$ 的严格下界见 U27 (3)。又 $q_1^T Z q_2=0$ 且 $q_1^T Z\Theta_L q_2=\lambda_1 p_1^T\Theta_L q_2=0$，后者由交叉块合同为对角。故 $Z(\Theta_L-t_3I)$ 在 $\operatorname{span}(q_1,q_2)$ 上正定，必须有至少两个正特征值。其特征值是 $z_i(t_i-t_3)$，所以
$$
 t_1<t_3 .
\tag{2}
$$
不预设 $t_1$ 和 $t_2$ 的次序。

## 2. 两非对角系数均在幂比上方

用 U29 记号，$\mathcal P(f)=\sum_i w_i f(t_i)$，其中 $w_i=z_i/\prod_{j\ne i}(z_i-z_j)$，符号 $+,+,-,+$，$\mathcal P(1)=\mathcal P(t)=0$。记
$$
 P_r=\mathcal P(t^r),\qquad h_r=P_{r+1}/P_r,\qquad
 e_r^2=h_r^2-P_{r+2}/P_r,\qquad h=h_\kappa,\quad e^2=e_\kappa^2 .
$$
对 $r>1$ 或 $r<0$，$P_r>0$，由 Jensen。置 $\Pi=\prod_i t_i$。对非对角格对的系数 $b,c_1,B,C_0$ 用 U29 (3)，得到
$$
 (b-h)(c_1-h)-e^2
 =\Pi^{\kappa/2} B C_0 P_{-\kappa}/P_\kappa>0.
\tag{3}
$$
这里 $M^2\det T=-\Pi^{\kappa/2}$。由 (1)、(2) 及 U29 §3，
$$
 h>\nu=L_{\kappa-1}(t_4,t_3)>t_4,\qquad
 e^2>\max(B^2,C_0^2).
\tag{4}
$$
该节只用 $t_1,t_2<t_3<t_4$ 与两非对角谱的跨越，并不需要 $t_1<t_2$。

证明 $b,c_1>h$。反之，由 (3) 只能 $b,c_1<h$。若 $t_1<t_2$，置 $\lambda=L_\kappa(t_4,t_2)<b$，用 (1)。若 $t_2<t_1$，置 $\lambda=L_\kappa(t_3,t_1)<\ell_{11}<b$，后两步用 (1)、U27 §2 的正核。两种情形的函数 $p(t)=t^\kappa(\lambda-t)$ 在定义 $\lambda$ 的两节点上等于同一正数 $K$，在其间严格较大、区间外严格较小。故
$$
 \mathcal P(p(t)(c_1-t))<0 .
$$
确实 $c_1>t_4$，与 $K(c_1-t)$ 比较，第一种情形在 $t_1,t_3$ 两项严格为负，第二种在 $t_2,t_4$ 两项严格为负。将 $\lambda$ 换成 $b$ 使左端再加 $(b-\lambda)P_\kappa(c_1-h)<0$，与 (3) 矛盾。

## 3. 幂比严格递减且严格凸

本节只需四个正节点 $t_1,t_2<t_3<t_4$ 及上一节的权号和两个消去条件。证明对于所有实数 $r>1$，
$$
 h_r\ \text{严格递减且严格凸，故}\quad
 e_r^2=h_r(h_r-h_{r+1})>e_{r+1}^2>0 .
\tag{5}
$$

置 $u=r-1>0$，$F(u)=P_{1+u}/t_4^{1+u}$。有 $F(0)=0,\ F(u)>0$。将负权项提出，得到
$$
 F'(u)=e^{-bu}G(u),\qquad
 G(u)=C+\sum_{i=1,2}D_i(1-e^{-a_i u}),\qquad
 b=\log(t_4/t_3)>0,\quad a_i=\log(t_3/t_i)>0 .
$$
这里 $b$ 仅本节用作对数；$D_i=w_i(t_i/t_4)\log(t_4/t_i)>0$，$C=F'(0)=\mathcal P(t\log t)/t_4>0$ 由严格凸性。于是 $G$ 严格正、递增且凹。

记 $r_0=(\log F)'=F'/F>0$，$l=(\log F')'=-b+G'/G$。直接求导得
$$
 r_0'=r_0(l-r_0),\qquad
 r_0''/r_0=(r_0-l)(2r_0-l)+l'.
$$
令 $R=ur_0,\ w=uG'/G,\ v=-u^2G''/G,\ x=bu$。有 $0<w<1,\ 0<v\le 2(1-w)$，因为 $G(u)-uG'(u)=C+\int_0^u s(-G''(s))\,ds$ 且 $-G''$ 递减。故
$$
 u^2 r_0''/r_0=(R+x-w)(2R+x-w)-w^2-v .
\tag{6}
$$

利用 $G$ 的上切线估计 $F/F'$ 的积分，
$$
 \frac1R=\int_0^1 e^{xs}\frac{G(u-us)}{G(u)}\,ds
 \ \le\ \int_0^1 e^{xs}(1-ws)\,ds=:D(x).
$$
固定 $w$，$1/D(x)$ 凸。给出短证：以 $e^{xs}(1-ws)/D(x)$ 为 $[0,1]$ 上随机变量 $Y$ 的密度 $f$，记 $S(t)=\Pr(Y>t)$。对 $0\le t<1$，
$$
 S(t)/f(t)=\int_0^{1-t}e^{xz}(1-wz/(1-wt))\,dz
$$
递减，使 $(\log S)'=-f/S$ 递减，故 $S(s+t)\le S(s)S(t)$ 对非负 $s,t$ 成立（超过支撑时左端零）。双重积分得 $\mathbb E Y^2/2\le(\mathbb E Y)^2$，即 $(1/D)''\ge0$。因此由零点切线，
$$
 R\ge R_*-\frac{1/2-w/3}{(1-w/2)^2}x\ge R_*-\frac23x,\qquad
 R_*=\frac1{1-w/2}.
$$
最后一步通分即 $(1-w)^2\ge0$。

若 $x\le 3R_*$，则 $R+x-w,\ 2R+x-w$ 分别至少为 $R_*-w+x/3,\ 2R_*-w-x/3$，二者为正，乘积至少 $(R_*-w)(2R_*-w)$，因差值为 $(x/3)(R_*-x/3)$。若 $x>3R_*$，由 $R>0$ 直接有相同乘积下界。因此 (6) 至少为
$$
 2R_*^2-3wR_*-2(1-w)=\frac{2w(w^2-2w+2)}{(2-w)^2}>0 .
$$
于是 $r_0''>0$。又 $r_0\to0$（$F\to w_4>0,\ F'\to0$），故 $r_0$ 严格递减。由
$\log(h_r/t_4)=\int_0^1 r_0(r-1+s)\,ds$
知 $h_r$ 严格递减且严格凸，证明 (5)。

## 4. 对偶投影给出严格相反的次序

令 $\widetilde b=b-B^2/b,\ \widetilde c_1=c_1-C_0^2/c_1$。用 [U26](U26-dual-pairing-cubic.md) §§1–2 的对偶代数，
$$
 T'=G,\quad \Theta'=\Theta^{-1},\quad \kappa'=-\kappa-2,\quad M'=M .
$$
两侧总行列式均负，四格可逆，故两侧交叉比都是两轴异值，U26 (1) 的正半定差和共同对角核构造仍成立，均不要求投影独立。U26 (2) 的核同构表明 $\Phi'(f')$ 与 $\mathcal P(t f'(1/t))$ 的核相同，故前者是后者乘某个固定非零向量。这里用 U18 及 U29 §2 的原投影秩一。

U29 §2 逐项展开的投影等式同样适用于交换侧：仅用共同对角核、合同非对角元等式与实余因子展开，不用 $\kappa'$ 和 $\tau'$ 正性。把非对角两格的对偶系数
$$
 \ell'=\frac{\ell}{\ell^2-\tau^2},\qquad
 \tau'=-\frac{\tau}{\ell^2-\tau^2}
$$
代入，约去投影公共非零向量和两格 $\ell'$ 的乘积，得
$$
 (\widetilde b-h_{\kappa+1})(\widetilde c_1-h_{\kappa+1})-e_{\kappa+1}^2
 = \Pi^{\kappa/2+1}\frac{B C_0}{b c_1}
       \frac{P_{-\kappa-1}}{P_{\kappa+1}} .
\tag{7}
$$
确实 $t(1/t)^{\kappa'}(1/t-\ell'_1)(1/t-\ell'_2)=t^{\kappa+1}(1-\ell'_1t)(1-\ell'_2t)$，逆幂变成 $t^{-\kappa-1}$，且 $\det G=\Pi\det T$。

左侧严格大于 (3) 左侧。因为 $b,c_1>h>0$，由 (4) 有
$$
 \widetilde b-h_{\kappa+1}
 = b-h+e^2/h-B^2/b>b-h>0 ,
$$
另一因子同理，而 (5) 给 $e_{\kappa+1}^2<e^2$。

右侧却严格小于 (3) 右侧。记 $t_*=\min(t_1,t_2)$，由
$$
 \frac{P_{-\kappa-1}}{P_{-\kappa}}\le \frac{\kappa+2}{\kappa t_*}
$$
可知两右侧的比值至多
$$
 \frac{\Pi}{b c_1 h}\frac{\kappa+2}{\kappa t_*}
 < \frac{t_3^2 t_4}{h^3}\frac{\kappa+2}{\kappa}<1 .
$$
第一条界直接对函数 $[(\kappa+2)/(\kappa t_*)]t^{-\kappa}-t^{-\kappa-1}$ 求二阶导，在 $t\ge t_*$ 凸，再用同一 Jensen 泛函。末步用 $h>L_{\kappa-1}(t_4,t_3)>t_4$，且
$L_{\kappa-1}(t_4,t_3)>\kappa t_3/(\kappa-1)$ 由两端递增，$[\kappa/(\kappa-1)]^2>(\kappa+2)/\kappa$。

两次严格比较矛盾，故 $n=1,c<0,m=1$ 不可能。结合 U27–U29，余下恰为 $m=2$，即 $c>0,n=1$ 或 $c<0,n=2$ 的必要筛选，尚非原不等式结论。
