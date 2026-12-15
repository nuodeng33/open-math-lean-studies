# L18：下界 $p=8/5$ 的反向有限行伸缩与配对 Schur 势

**目标与范围。** 本稿把 $p=8/5$ 的全部严格下界违例排除，归约成两个正实数 $t,w$ 上的配对证书问题。这里只证明归约及可调用的两类势，参数覆盖由独立证书完成，不预设覆盖已闭合。沿用 [U57](U57-paired-Schur-potentials.md) 的行投影配对，有限伸缩不等号相反，幂、积分与附加势均需改动。经典证明，未 Lean。

## 1. 严格最小值上的必要冲突

固定两个有限块行输出维数 $m,n$，允许任意有限列数及各列相容有限宽度，实、复均可。若有严格违例，由 [L01](L01-positive-signed-span.md) §2（正则参数零）可取全局最坏实现，删去零列，令
$$
 C=C_p(T),\qquad S=CC^\top,\quad Q=TT^*,\qquad
 \|S\|_{4/5}=1,\quad \|Q\|_{4/5}=\gamma<1,\qquad
 W=(Q/\gamma)^{1/5},\quad H=S^{1/5}.
$$
这里 $\|B\|_s=(\operatorname{tr}|B|^s)^{1/s}$，$C_{ij}=\|T_{ij}\|_p$。有 $S\succ0,S_{12}>0$。沿标量列外积的线性依赖消列可保持 $S$ 与最小值，故可设外积线性独立，列数为二或三。两列情形按 [L17b](L17b-quartic-large-spectrum.md) §2：真实梯度 $S^{-1/5}C$ 若有非正槽，至多一列双正，应用 [D01](D01-davis-source-audit.md) 已复核的外部 Davis **Opposite**；否则由 [L03](L03-dual-transfer.md) 得到共轭指数 $8/3$ 违例，违反 U57。全程不需把任意三列下界当成两列对偶。

余下三列取 $P$ 为任一行投影，标量端也用 $P$ 表示相应坐标投影。由 [L05](L05-three-ray-lower-bound.md) (7)–(8)，
$$
 \mathcal C(W)>\mathcal C(H),\qquad
 \mathcal D_4(W)\le\mathcal D_4(H),\qquad
 \mathcal D_4=2\mathcal C+\mathcal W,\quad
 \mathcal C(B)=\operatorname{tr}P B(I-P)B^3,\quad
 \mathcal W(B)=\|P B^2(I-P)\|_2^2 .
$$
恒等式由 $L_4(x,y)=2(x-y)(x^3-y^3)+(x^2-y^2)^2$；故必有
$$
                         \mathcal W(W)<\mathcal W(H).                \tag{1}
$$
按任一行伸缩，$D_\rho=\sqrt\rho P+I-P$，则 $C_p(D_\rho T)=D_\rho C$。由全局性，
$$
 \operatorname{tr}(D_\rho W^5 D_\rho)^{4/5}
   \ge\operatorname{tr}(D_\rho H^5 D_\rho)^{4/5}\qquad(\rho>0),
 \qquad\operatorname{tr} W^4=\operatorname{tr}H^4.
$$
在 $\rho=1$ 取一阶导数得 $\operatorname{tr}P W^4=\operatorname{tr}P H^4$；即使 $W$ 奇异，也可在 $W^{5/2}D_\rho^2W^{5/2}$ 的固定支撑上微分。另由 [L17a](L17a-dual-moment-large-spectrum.md) (1)，两行各有
$$
                  \|P W^3 P\|_{4/3}<(H^3)_{ii}                       \tag{2}
$$
（$i$ 为所选行）。这里用的是真实带符号 Euler 对偶，零原块在 L05 (4) 以单侧范数界处理。

此后把 $H,W$ 同除以原 $\lambda_{\max}(H)$，以上比较不变。以下 $t$ 是次特征值，不是 L05 的指数。令
$$
 Y=W^2,\quad Y_0=H^2,\quad
 \operatorname{spec}H=\{1,t\},\quad 0<t<1,\quad r=t^2.
$$
交换行使 $Y_0$ 在第一行的谱分布为 $w\delta_1+(1-w)\delta_r$，$0<w\le1/2$；第二行在 $1$ 的权为 $1-w$。两行均值
$$
 u=w+(1-w)r,\quad v=1+r-u,\qquad uv=t^2+w(1-w)(1-t^2)^2 .
$$

## 2. 两类可加的凸势

在任一行取 $PYP$ 的正交谱基，记这些单位向量对 $Y$ 的谱分布为 $\nu_i$，标量端为 $\nu_*=\omega\delta_1+(1-\omega)\delta_r$，$\omega=w$ 或 $1-w$。称 $U$ 可用，若它关于概率权凸，谱自变量二次齐次，且
$$
                              \sum_i U(\nu_i)\le U(\nu_*).           \tag{3}
$$
只需有限支撑概率分布。以下函数 $f$ 是可用势在 $\nu_*$ 的一阶变分，忽略加法常数并允许将相应势同乘正常数。故允许非零、非负线性组合。

**F 类。** 对 $-1<c<\infty,\ c\ne0$，取 $s=4/5$，
$$
 k_\nu(\xi)=\int\frac{x^{5/2}}{\xi+x^{5/2}}\,d\nu(x),\quad
 V_c(\nu)=\int_0^\infty\xi^{s-1}
       [c k_\nu(\xi)-\log(1+c k_\nu(\xi))]\,d\xi .
$$
对 $B\succeq0$，$\operatorname{tr} B^s$ 为正常数乘 $\int_0^\infty\xi^{s-1}\operatorname{tr}\log(I+B/\xi)\,d\xi$，由逐谱伸缩即得。取 $B=W^5$，$B^{1/2}(I+cP)B^{1/2}$ 替代 $B$ 后，由行列式引理，相对于 $c=0$ 的函数增量减去一次项 $c s\operatorname{tr}P W^4$，恰为**负**的同一常数乘
$$
 \int_0^\infty\xi^{s-1}\operatorname{tr}_{P}[cK_\xi-\log(I+cK_\xi)]\,d\xi,
 \qquad K_\xi=P B(\xi+B)^{-1}P|_{\operatorname{ran}P}.
$$
伸缩比较在原低指端为 $\ge$，两项抵消后得到上式积分的 $\le$。对角 Jensen 于是给 (3)，标量端等号。零端 $0\preceq K_\xi\preceq I$，无穷端余式为 $O(\xi^{-2})$，一次项也可积。凸性、二次齐次及在有限支撑并集上的变分均由积分直接得出。

令 $T_0=t^5$，以下两种参数次序均可：
$$
 L>1>y>t,\qquad\text{或}\qquad 1>L>t>y>0,\qquad
 1+c=\frac{L^5 y^5}{T_0},\quad
 \omega=\frac{T_0(L^5-1)(1-y^5)}{(1-T_0)(L^5 y^5-T_0)}.            \tag{4}
$$
取 $z=\sqrt{x}$，相应的一阶变分为
$$
 \begin{aligned}
 D_j(z)&=z^4+jz^3+j^2z^2+j^3z+j^4,\qquad g_j(z^2)=\frac{z^4}{j D_j(z)},\\
 F(x)&=|(L^5-1)(L^5-t^5)| g_L(x)+|(1-y^5)(y^5-t^5)|g_y(x).
 \end{aligned}                                                       \tag{5}
$$
确实，$k_{\nu_*}/(1+c k_{\nu_*})=[(\omega+(1-\omega)T_0)\xi+T_0]/[(\xi+L^5)(\xi+y^5)]$，代 (4) 即得，两残数均正且其比为 (5) 的系数比。对 $k$ 微分给 $c^2 k/(1+ck)$。相减两个简单分式，用 $\int_0^\infty \xi^{s-1}/(\xi+d)\,d\xi=\mathrm{const}\ d^{s-1}$，每个极点贡献为正常数乘
$z^5(z^{-1}-j^{-1})/(j^5-z^5)=g_j(z^2)$。重合时取极限，零端为零。

**Z 类。** 用 (2) 在互补行得到 [R02](R02-compression-potentials.md) §3 的 $V_+$，作用于把 $x$ 映到 $x^{3/2}$ 后的分布，指数 $4/3$。按 L17a §2 的 $U_+$ 压缩与对角 Jensen，它满足 (3)，二次齐次且凸。具体地，相应原矩阵量为
$\operatorname{tr}((I-P)W^3(I-P))^{4/3}-\operatorname{tr}W^4+(4/3)\operatorname{tr}P W^4$；前项由 (2) 比较，后两项已配平。按 L17a (4) 除以 $4/3$，得
$$
 D=\omega+(1-\omega)t^3,\qquad
 \ell^3=1+t^3-D,\quad B=t^3/\ell^3,\quad C_0=D-B,\qquad
 Z(z^2)=Bz+C_0\frac{z^3}{z^2+\ell z+\ell^2}.                       \tag{6}
$$
有 $B>0,\ C_0=\omega(1-\omega)(1-t^3)^2/\ell^3>0$。本类并非断言带符号低指梯度自动给出全局高指极值。

两类均有 $f'(r)>r f'(1)$。因为
$$
 \frac{g_j'(z^2)}{z^2}=\frac{z^3+2jz^2+3j^2z+4j^3}{2D_j(z)^2},
\quad
 \frac{Z'(z^2)}{z^2}=\frac{B}{2z^3}
              +\frac{C_0(z^2+2\ell z+3\ell^2)}{2z(z^2+\ell z+\ell^2)^2}
$$
在 $z>0$ 严格递减（对 $z$ 微分，负导数清正分母后均为正系数）。

## 3. 配对条件和消去移位

沿用 U57 §§3–4；为避免歧义逐项写出接口。对任一行的上述 $f$ 及移位 $a>0$，置
$$
 \begin{aligned}
 p_1&=f'(1),\quad p_r=f'(r),\qquad
 q_f=\frac{2(f(1)-f(r))/(1-r)-p_1-p_r}{(1-r)^2},\\
 F_2&=\frac{p_r-p_1}{2(1-r)}+\frac{1+r+2a}{2}q_f,\quad
 F_1=-p_1-q_f(r+a)^2-2F_2,\quad
 E=-f(1)-F_1-F_2+q_f(r+a)^2(1+a),\\
 \Pi_{f,a}(x)&=f(x)+F_1 x+F_2 x^2+E-\frac{q_f(1+a)^2(r+a)^2}{x+a}.
 \end{aligned}                                                       \tag{7}
$$
在 $1,r$ 均为双零。以下任一条件即与 (1) 冲突：

* 两行各自有可用变分 $f,f'$ 及各自的移位 $a,b>0$，$ab\le uv$，均满足 $q>0,\ \Pi(x)\ge0$ 对所有 $x\ge0$；
* 任一行有可用变分 $f$ 使 $q_f=0,\ \Pi_{f,a}\ge0$ 对所有 $x\ge0$。

第一种正是 U57 (5)–(7) 的行配对：那里的推导只用 (3)、两行二次矩各自配平、$p_r>r p_1$ 及正半定 $Y$。特别地取 $d=a/u,B_d$ 如 U57 §3，$\mu=(a+v)^2,\theta=u/q_f$，可在固定一次矩 $u$ 上支撑
$\theta U-\lambda m_1^2+\theta F_2m_2-\mu m_1 B_d$；其中 $\lambda$ 如 U57 §4，$m_j=\int x^j\,d\nu$。另一行交换 $u,v$ 并改用 $b$。由同一非对角块作 Schur 补，配对后 $\lambda+\lambda'-u(a+v)-v(b+u)>0$，得 $\mathcal W(W)\ge\mathcal W(H)$。此处 (2) 只为 Z 类所需。

第二种无需配对。以第一行为例，取 $\lambda=-F_1/(2u)=(p_r-rp_1)/(2u(1-r))>0$。则 $\mathcal E=U-\lambda m_1^2+F_2 m_2$ 在 $\nu_*$ 的变分加常数即 $\Pi_{f,a}$；由双零沿谱值伸缩得 $2\mathcal E(\nu_*)=\int x\Pi_{f,a}'(x)d\nu_*=0$。固定 $m_1=u$ 后凸性给 $\mathcal E\ge0$，齐次缩放及全零分布也成立。因此
$$
 0\le\sum_i\mathcal E(\nu_i)
 \le\lambda [\mathcal W(W)-\mathcal W(H)]
$$
由 (3) 及 $\sum_i m_1(\nu_i)^2=\operatorname{tr}P W^4-\mathcal W(W)$ 即得。第二行相同。

最后 (7) 关于 $f$ 线性，且
$$
 \Pi_{f,a}(x)-\Pi_{f,b}(x)
   =q_f(x-1)^2(x-r)^2\left(\frac1{x+b}-\frac1{x+a}\right).           \tag{8}
$$
可由两双零及最高次项比较，或直接展开。故 $q_f>0$ 时可调大移位；$q_f=0$ 时移位无关。特别地，若两个可用变分 $F,Z$ 在同一正辅助移位均有 $\Pi\ge0$，$q_F>0>q_Z$，则 $q_F Z-q_Z F$ 满足第二种条件。该辅助移位不受 $ab\le uv$ 约束，因为此时根本不作两行配对。
