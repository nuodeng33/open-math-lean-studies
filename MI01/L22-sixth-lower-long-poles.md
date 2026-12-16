# L22：六次谱下侧的长行双极点及互补压缩修正

**范围。** $q=6,\ p=12/7$，只讨论在两个输出维数固定、任意有限列数和相容列宽下的严格全局最坏点；允许实或复块，不要求逐槽梯度非负。用 [L20 总引](L20-index-balanced-three-rays.md) 的 $W,H$，同除以 $H$ 原最大谱值。以下 $r\in(0,1)$ 是 $H$ 的**实际**谱比，不是半幂谱比；$w\in(0,1/2]$ 为短行在谱点 1 的权。沿用 [R16](R16-sixth-mixed-moments.md) 的 $\Delta_i=\mathcal W_i(W)-\mathcal W_i(H)$ 及 $\tau,R$。

若 $\Delta_3\ge0$，则不可能有三独立标量列外积。这里只证明这一**附条件**的排除，不把上侧的半幂估计或伸缩结论移植到下侧，也不排除一般两列。经典证明加整数和仿射外包证书，未 Lean。

## 1. 正确的伸缩与变分

假定有三独立外积。由 [L05](L05-three-ray-lower-bound.md) 及 [L17a](L17a-dual-moment-large-spectrum.md) §1，行和总质量配平，$\Delta_1>0$、短行压缩严格，故可用 R16 的混合矩引理及其 §1 纯代数后果（包括 $c\ge1$ 的 U64 交接）。[L19](L19-two-channel-support.md) 要求 $\Delta_2+R\Delta_1\le0$，故只余 $\tau>R$，即
$$
 0<r<1/2,\qquad P=P_1(r)>0,\quad G=-P_0(r)>0,\qquad
 w<r^4G/(P+r^4G),\qquad G/P<9/4.                         \tag{1}
$$
$P_1,P_0$ 如 R16 (2) 下的多项式。

现用**长行**，记投影 $P_L$、谱矩 $D_i=1-w+wr^i$，参考分布 $\nu_*=(1-w)\delta_1+w\delta_r$。置
$$
 T=r^7,\quad L=\ell^7,\quad y=rz,\quad Y=y^7,\qquad
 T<L<1,\quad 0<z<1,\quad
 w=\frac{(1-z^7)(L-T)}{(1-T)(1-Lz^7)}.                    \tag{2}
$$
等价地 $z^7=(L-T-w(1-T))/(L(1-w(1-T))-T)$，只需 $T+w(1-T)<L<1$。于是 $1+\xi=LY/T\in(0,1)$，$\xi<0$。对谱分布 $\nu$ 置 $k_\nu(a)=\int x^7/(a+x^7)d\nu(x)$，
$$
 \mathcal V(\nu)=C\int_0^\infty a^{-1/7}[\xi k_\nu(a)-\log(1+\xi k_\nu(a))]\,da .
$$
这是下侧 [L18 §1](L18-paired-lower.md) 的行伸缩势，指数 $6/7$。固定 $\xi$，积分在两端为 $O(a^{-1/7}),O(a^{-15/7})$；零谱允许。由原下侧的最坏比例及质量配平，
$\operatorname{tr}(D_\rho W^7D_\rho)^{6/7}\ge\operatorname{tr}(D_\rho H^7D_\rho)^{6/7}$ 对长行乘 $\rho>0$ 成立。取 $\rho^2=1+\xi$，由迹对数公式和对角 Jensen，在长行任意正交单位基上取 $W$ 的谱分布 $\nu_i$ 得 $\sum_i\mathcal V(\nu_i)\le\mathcal V(\nu_*)$。

记 $Q_b(x)=\sum_{i=0}^6 b^{6-i}x^i,\ P_j(x)=\sum_{i=0}^4 j^{4-i}x^i$。$k_*/(1+\xi k_*)=(D_7 a+T)/[(a+L)(a+Y)]$ 的留数比为 $1:(1-Y)(T-Y)/[(1-L)(L-T)]$；单极 $b^7$ 的变分积分为公共正系数乘 $x^6/(bQ_b(x))$。故可选 $C>0$ 使变分为
$$
 F(x)=x^6/Q_\ell(x)+\eta x^6/Q_y(x),\qquad
 \eta=\frac{\ell(1-Y)(T-Y)}{y(1-L)(L-T)} .
$$
再置 $M=w+(1-w)r^5,\ j=M^{1/5}, B=r^5/M,\ K=(1-B)(1-M)=D_5-B$。由 L17a §§1–2 的**互补**行压缩势 $V_+$，除以 $6/5$ 后的变分为
$$
 Z(x)=B x+K x^5/P_j(x).
$$
其基上求和同样不超过参考值，故 $f=F+\mu Z,\ \mu\ge0$ 是可用凸势 $\mathcal F$ 的变分。两个势皆六次齐次，均取在同一长行。

## 2. 双切与矩阵结论

令 $h(x)=D_4 x^2+D_2 x^4$，$H_0=2(1-r)^3(1+r)(D_4-r D_2)>0$。设
$$
 \begin{aligned}
 \lambda&=\frac{(1-r^3)(r f'(1)+f'(r)/r)-6r(f(1)-f(r))}{H_0},\\
 a&=(\lambda h'(1)-f'(1))/3,\\
 \beta&=[f(1)-f(r)+a(1-r^3)-\lambda(h(1)-h(r))]/(1-r^3)^2,\\
 \alpha&=a-2\beta,\qquad E=\lambda h(r)-f(r)-\alpha r^3-\beta r^6 .
 \end{aligned}
$$
这是 [R16a (3)](R16a-sixth-long-pole.md) 的纯双切代数，取 $A_i=D_i$；直接代入也见
$$
 \Pi(x)=f(x)+E+\alpha x^3+\beta x^6-\lambda h(x)
$$
在 $r,1$ 处均有双零。下两节验证
$$
                     \lambda,\alpha,\beta,E>0,\qquad \Pi(x)\ge0\quad(x\ge0).  \tag{3}
$$
设 $m_i=\int x^i d\nu(x)$，用
$\mathcal E=\mathcal F+\alpha m_3^2/(2D_3)+\beta m_6-\lambda m_2m_4$。
沿参考同比伸缩有 $6\mathcal E_*=\int x\Pi'(x)d\nu_*=0$。固定 $m_2=D_2$ 后凸性和 (3) 给 $\mathcal E\ge\int\Pi\,d\nu\ge0$；六次齐次性恢复一般有限谱分布（全零取等）。选 $P_L W^2P_L$ 的正交单位谱基，$m_2m_4$ 的和精确给 $\operatorname{tr}P_LW^2P_LW^4$，$m_3^2$ 的和不大于 $\operatorname{tr}(P_LW^3P_L)^2$。换行不改 $\Delta_i$，故
$$
            0\le\sum_i\mathcal E(\nu_i)\le\lambda\Delta_2-\alpha\Delta_3/(2D_3).
$$
这与 $\Delta_2+R\Delta_1\le0,\Delta_1>0$ 矛盾。

## 3. 图 A：极小权时无需互补项

置 $z_0=13/20$，$w_*$ 为 (2) 在 $\ell=r^{2/3}, z=z_0$ 时的值。若 $w\le w_*$，取此 $\ell$，由右端关于 $z$ 严减，选 $z\in[z_0,1)$ 使 (2) 成立，置 $\mu=0$。使用 [check_l22a.py](check_l22a.py) 的整数证书。置 $v=r^{1/3}\in(0,4/5)$，
$O=(1-T)(1-Lz^7)$，$A_i=OD_i$。脚本把 $h$ 乘 $O$，$\lambda$ 除 $O$，其余不变；其 $\beta$ 直接按两点导数求差，同 §2 唯一解。

$Q=Q_\ell Q_y,\ m=y(1-L)(L-T),\ \mathrm{Den}=m Q(1)^2 Q(r)^2$。按 R16a §4 同法取 $Y_0=\mathrm{Den}[(1-r^3)(F'(1)+F'(r)/r^2)-6(F(1)-F(r))]$，$E,\alpha,\beta$ 各乘 $S=6(1-r^3)O H_0\mathrm{Den}$。整式长除得
$$
 S Q(x)\Pi(x)=(x-r)^2(x-1)^2\sum_{i=0}^{14} U_i x^i.
$$
对 $Y_0$、缩放后三个系数、除 $U_{12}$ 外的每个 $U_i$、$U_{11}+U_{12},U_{12}+U_{13}$，共 20 项，去掉共同因子 $v^k$ 后按各自双次数清分母代
$v=4X/[5(1+X)],\ z=(13+20Y')/[20(1+Y')]$。所有系数皆严格正；$Y'=0$ 亦可。$U_{12}<0$ 时，$x\le1$ 用第 11 项吸收，$x\ge1$ 用第 13 项吸收，得 (3)。

## 4. 图 B：混合两种势，保留小谱相对尺度

若 $w\ge w_*$ 且满足 (1)，取 $L=3M/2$，则 $T+w(1-T)<L<1$，因为 $r^7<r^5$ 且 $M\le(11/4)r^4$。取
$$
 v=j^{1/7},\quad u=r/j,\quad e=u^2/v,\quad\mu=j/u^3,\quad
 \ell=(3/2)^{1/7}v^5,\quad \chi=r/\ell,\quad a_0=r^4/\ell^6 .
$$
这里 $v$ 和图 A 的变量不同。$0<u,v<1,\ j\le(11/4)u^4,\ \mu\le(11/4)u$。又
$M\ge T+w_*(1-T)\ge(1-z_0^7)r^{14/3}$，故
$e=r^2M^{-3/7}\le(1-z_0^7)^{-3/7}<1.03$。
[check_l22b.cpp](check_l22b.cpp) 在此三变量盒外包，仅按 (1)、$u^2=ev$ 及上述限制剪枝；取 $\mu$ 的区间上界，或用 $j/u^3$ 直接算。程序中 $Z=z^7,\ B=u^5,\ a_0=e^2/(3/2)^{6/7}$，
$$
 \eta_0=\eta/r^2=\frac{a_0(1-Z)(1-TZ)}{z(1-L)(1-T/L)}.
$$
取 $X=x/r,\ A=\sum_{i=0}^6\chi^i X^i,\ C=\sum_{i=0}^4 u^i X^i$。不在 $r\to0$ 时直接除小量，使用
$$
 \frac{f(rX)}{r^2}=\frac{a_0 X^6}A+\frac{\eta_0 X^6}{Q_z(X)}
                      +uX+\frac{K X^5}C .
$$
在 $X=1$ 可同时得 $f(r)/r^2$ 和 $f'(r)/r$。程序的 E 是 $E/r^2$。写
$$
 \mathscr R(x)=\Pi(x) Q_\ell(x)Q_y(x)P_j(x)
 =(x-r)^2(x-1)^2\sum_{i=0}^{18} U_i x^i .
$$
验证 $U_i>0$（除 $i=16$）及 $U_{15}+U_{16},U_{17}+U_{16}>0$，如图 A 足够。各次的恢复如下：

* $i\le9$：$\mathscr R(rX)/(r^2\ell^6r^6j^4)$ 用上述低侧式清分母，再乘 $(1-X)^{-2}(1-rX)^{-2}$ 取前十项，即 $U_i r^i/(\ell^6 r^6 j^4)$。
* $i\ge15$：只取 $\mathscr R$ 的 $22,21,20,19$ 次，即 $\beta,\beta h_1,\beta h_2-\lambda D_2,\beta h_3-\lambda D_2 h_1+\alpha$，$h_i$ 是 $\ell,y,j$ 的 $i$ 次完全齐次对称式。反向除两对首一因子；同时验 $U_{15}-rU_{16}>0$。
* $10\le i\le14$：令 $B_l=[x^l]\mathscr R(x)/(1-x)^2$。若 $v>1/2$ 的盒用递降 $U_i=B_{i+2}+2r U_{i+1}-r^2 U_{i+2}$；其余只须 $B_{12},\ldots,B_{16}>0$。因递推展开后其系数为 $(l-i-1)r^{l-i-2}$，另有 $r^{15-i}[(16-i)U_{15}-(15-i)rU_{16}]>0$。
* 在 $v\le.02,\lambda<6$ 的触零尾可跳过直接 $B_l$ 差值。$j,y\le\ell$，乘积 $Q_\ell Q_y P_j$ 的 $k$ 次系数至多 $49\ell^{16-k}$。由 $x^6Q_yP_j$ 的一项及 $-\lambda h$ 的全部负项，
$$
 B_l\ge j^{16-l}-49\lambda(1+\ell^2)(1-\ell)^{-2}\ell^{18-l}
         \ge j^{16-l}-400\ell^{18-l}>0,\quad 12\le l\le16 .
$$
末式因 $j^{16-l}/\ell^{18-l}\ge(3/2)^{-6/7}v^{-2}$。代码在更小闭阈值 $.01999$ 内用此项，且必验 $\lambda<6$。

## 5. 重放

脚本置于 [check_r12.cpp](check_r12.cpp) 同目录。图 B 采用 [R12 §4](R12-long-row-compact.md) 的仿射误差外包和零异常断言；IEEE binary64 最近舍入，关闭 fast-math 与乘加融合，开启断言。图 A 用 Python 3 + SymPy 整数环。

~~~text
python3 -IB check_l22a.py
g++ -std=c++17 -O3 -frounding-math -ffp-contract=off check_l22b.cpp -o /tmp/check_l22b
/tmp/check_l22b
~~~
图 A 首末输出分别为 Y 74 102 31 3296、Q12+13 77 146 41 6174。图 B 重放 OK: 12407 24813 37（含剪枝叶、节点、最大深度）。
