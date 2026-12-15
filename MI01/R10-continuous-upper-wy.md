# R10：连续指数上界伸缩的 Wigner–Yanase 比较，$3\le q\le4$

**定理。** $A\succeq0$ 作用在两个有限维空间的正交和上，$H\succ0$ 为二阶标量参考阵，$H_{12}\ne0$。$P$ 表示一行投影或相应标量坐标投影，$D_x=\sqrt{x}P+I-P$。置 $3\le q\le4$，$s=q/(q-1)$。若
$$
 \operatorname{tr}(D_x A^{q-1}D_x)^s\le\operatorname{tr}(D_x H^{q-1}D_x)^s
 \quad(x>0),\qquad \operatorname{tr}A^q=\operatorname{tr}H^q,
$$
则
$$
 \mathcal W(A)\ge\mathcal W(H),\qquad
 \mathcal W(R)=\|P R^{q/2}(I-P)\|_2^2 .
 \tag{1}
$$
等号必有 $\mathcal C(A)=\mathcal C(H)$，其中 $\mathcal C(R)=\operatorname{tr}P R(I-P)R^{q-1}$。不要求谱比下界或固定尺寸。经典证明，附精确整数证书，未 Lean。

**上界应用的范围。** 结合 [U51](U51-wigner-yanase-support.md) 得：在 $8/3\le p<3$，固定两行输出维数、允许任意列数及相容有限列宽的严格全局最坏点，不可能有三个独立的标量列外积；若有两列最坏点，[U07](U07-two-column-curvature.md) 的失配满足 $2(g_{\rm mis}/S_{12})^2>c$，$c$ 为 U51 在参考谱比处的正系数。这不是说任何三列输入都已排除，也没有单独排除全部两列极值。方法把 [U57](U57-paired-Schur-potentials.md) 的单点配对推广到实指数；与 [U58](U58-two-sided-window.md) 的局部稳定法不同，无须在某个指数附近取极限。

## 1. 配对接口

同除 $A,H$ 以 $\lambda_{\max}(H)$。令 $Y=A^{q/2}$，$Y_0=H^{q/2}$，$m=2(q-1)/q$，$\kappa=2m\in[8/3,3]$，故 $A^{q-1}=Y^m$。沿用 U57 的 $1,r=t^2$ 为 $Y_0$ 两谱值，$0<t<1$；交换行可令第一行在 $1$ 的权 $0<w\le1/2$，两行均值 $u=w+(1-w)r,\ v=1+r-u$。特别 $uv=t^2+w(1-w)(1-t^2)^2$。交换行不改变假设（用 $1/x$）。

对一行权 $\omega=w$ 或 $1-w$，取 $L>1>y>t$ 或 $1>L>t>y>0$，使
$$
 \omega=\frac{t^\kappa(L^\kappa-1)(1-y^\kappa)}
               {(1-t^\kappa)(L^\kappa y^\kappa-t^\kappa)} .
 \tag{2}
$$
则 $1+c=L^\kappa y^\kappa/t^\kappa$ 给出该行的非平凡伸缩。按 U57 §§1–2 和 U58 §2.1（这里只用 $1<s<2,\ ms=2$），在 $PYP$ 的谱基中各向量对 $Y$ 的分布 $\nu_i$ 满足
$\sum_i m_2(\nu_i)=m_2(\nu_*)$、$\sum_i U(\nu_i)\le U(\nu_*)$，其中 $\nu_*=\omega\delta_1+(1-\omega)\delta_r$，$m_j(\nu)=\int x^j\,d\nu(x)$。$U$ 对概率权凸，对谱变量二次齐次；同乘正常数后其在 $\nu_*$ 的一阶变分为
$$
 \begin{aligned}
 f&=A_\kappa g_L+B_\kappa g_y,\\
 A_\kappa&=|(L^\kappa-1)(L^\kappa-t^\kappa)|,\qquad
 B_\kappa=|(1-y^\kappa)(y^\kappa-t^\kappa)|,\\
 g_j(x)&=x^m\frac{x^{2-m}-j^{2(2-m)}}{x^m-j^{2m}}.
 \end{aligned}                                                        \tag{3}
$$
极点取连续延拓，零处取零。此处 $U$ 是有限伸缩的对数势，不是仅由两行挤压或纯轴测试得到的量。零谱时在固定支撑取导和对角 Jensen 均如 U57。

记 $p_1=f'(1),\ p_r=f'(r)$，对正移位 $a$ 写
$$
 \begin{aligned}
 q_f&=\frac{2(f(1)-f(r))/(1-r)-p_1-p_r}{(1-r)^2},\\
 F_2&=\frac{p_r-p_1}{2(1-r)}+\frac{1+r+2a}2q_f,\quad
 F_1=-p_1-q_f(r+a)^2-2F_2,\quad E=-f(1)-F_1-F_2+q_f(r+a)^2(1+a),\\
 \Pi_{f,a}(x)&=f(x)+F_1x+F_2x^2+E-\frac{q_f(1+a)^2(r+a)^2}{x+a}.
 \end{aligned}
$$
由 U57 §§3–4，若两行各取到正移位 $a,b$，$ab\le uv$，相应变分均满足
$$
 p_r>r p_1,\qquad q_f>0,\qquad
 \Pi_{f,a}(x)>0\quad(x\in[0,\infty)\setminus\{r,1\}),                 \tag{4}
$$
则 (1) 成立。第二行以 $b$ 代 $a$。这里 U57 (7) 的系数严格正只用 $p_r>r p_1$；势的显式代数只用 (3) 前述凸性、齐次性及两条和式，不要求 $q=4$。直接展开有
$$
 \Pi_{f,a'}-\Pi_{f,a}=q_f(x-1)^2(x-r)^2
                 \big[(x+a)^{-1}-(x+a')^{-1}\big],
 \tag{5}
$$
故 (4) 对增大移位保持。本稿只在变分层面使用正混合，不把混合中单个核作为可单独伸缩的势。

## 2. 共同的 Stieltjes 变量

对 $j>0,\ z=\sqrt x>0,\ u_0=\log(z/j)$ 有
$$
 g_j(x)=x j^{2-2m}\,\Phi_m(2\cosh u_0),
 \qquad \Phi_m(2\cosh u_0)=\frac{\sinh((2-m)u_0)}{\sinh(m u_0)} .
$$
有非零正测度 $\mu_m$，支于 $[1,\infty)$，$\int (1+\chi)^{-1}d\mu_m(\chi)<\infty$，使
$$
 \Phi_m(w_0)=\int\frac{d\mu_m(\chi)}{w_0+\chi}\quad(w_0>0),\qquad
 g_j(x)=j^{3-\kappa}\int\frac{z^3}{z^2+\chi j z+j^2}\,d\mu_m(\chi).
 \tag{6}
$$

证明：以 $u_0=\operatorname{arcosh}(w_0/2)$ 的主支延拓。商是偶函数，在 $u_0=0$ 可去，故 $(-2,2]$ 上除极点外两侧延拓相同。$|\Im u_0|<\pi$ 内非零的分母零点仅 $\pm i\pi/m$，合为简单极点 $-\chi_0=2\cos(\pi/m)$，$\chi_0\in[1,\sqrt2]$，留数为
$$
            2\sin(\pi/m)\sin((2-m)\pi/m)/m>0 .
$$
对 $\chi=2\cosh v>2$，割线上侧 $u_0=v+i\pi$，故
$$
 \Im\Phi_m(-\chi+i0)=
 -\frac{\sin(m\pi)\cos(m\pi)\sinh(2v)}
        {|\sinh(m(v+i\pi))|^2}\le0 .
$$
端点 $-2$ 有界，复无穷端为 $O(|w_0|^{2-2m})$（由 $e^{u_0}\sim w_0$）。沿割线作 Cauchy 积分即得 (6)：留数给原子，其余密度为 $-\pi^{-1}\Im\Phi_m(-\chi+i0)$。端点界同时保证所述可积性；$m=3/2$ 时仅剩 $\chi=1$ 的原子。对固定 $j,t>0$，正紧 $x$ 上的一阶导也有 $O((1+\chi)^{-1})$ 界，故可逐项取 (4) 各线性量。$x=0$ 时核为零。单核 $G_j(z^2)=z^3/(z^2+\chi jz+j^2)$ 满足
$$
 G_j'(z^2)/z=\frac{z^2+2\chi jz+3j^2}{2(z^2+\chi jz+j^2)^2}
$$
对 $z>0$ 严格递减且为正（微分清分母即得），故 $p_r>t p_1>r p_1$。

## 3. 两图及权比夹逼

固定共同的 $\chi\ge1$。由 (6)，除去正因子后只需对 $G_L+\rho_\kappa G_y$ 验证 (4)，其中
$$
             \rho_\kappa=\frac{B_\kappa y^{3-\kappa}}
                                 {A_\kappa L^{3-\kappa}} .
$$

**图 A。** 任一行任意 $0<\omega<1$，取 $a=2/5,\ L=11/10$。式 (2) 对 $y=t,1$ 依次给 $1,0$，故可在 $t<y<1$ 中取到。此时
$$
 \rho_\kappa=\frac{y^3}{L^3}\,
   \frac{1-y^\kappa}{L^\kappa-1}
   \frac{1-(t/y)^\kappa}{1-(t/L)^\kappa}
 \ \le\ \frac{13}{10}\rho_3.
$$
确实 $(1-x^\kappa)/(1-x^3)$ 在 $0<x<1$ 递减（允许恒定；取对数导数，用 $z/(e^z-1)$ 递减），且 $t/y>t/L$。余下用 $1-y^\kappa\le1-y^3$ 及 $(L^3-1)/(L^\kappa-1)\le (L^3-1)/((8/3)(L-1))<13/10$。

若 $uv\ge4/25$，两行都用 A。否则首行用 A，第二行用下图，实际移位 $b=5uv/2$。

**图 B。** $0<L<4/5,\ 0<n<1,\ t=2n L^2/3,\ y=nt$。式 (2) 令 $\omega=1-w$ 等价于
$$
 w=w_\kappa=\frac{(L^\kappa-t^\kappa)(1-n^\kappa)}
                 {(1-L^\kappa n^\kappa)(1-t^\kappa)},\qquad
 \rho_\kappa=\frac{y^3}{L^3}\,\frac{1-y^\kappa}{1-L^\kappa}
                   \frac{n^{-\kappa}-1}{1-(t/L)^\kappa}.            \tag{7}
$$
固定 $L,n$ 时 $w_\kappa\ge w_3$、$\rho_\kappa\le\rho_3$。为证之，令
$$
 F(x)=\partial_\kappa\log(1-x^\kappa)=
            \frac{-\log x}{\exp(-\kappa\log x)-1},\qquad F(1)=1/\kappa .
$$
$F(e^{-s_0})$ 在 $s_0\ge0$ 上递减、凸，导数属于 $[-1/2,0]$；由 $z/(e^z-1)=(z/2)\coth(z/2)-z/2$ 的二阶导为正及两端斜率即得。因此
$$
 \partial_\kappa\log w_\kappa
 =\log L+F(t/L)-F(t)+F(n)-F(Ln)\le0.
$$
另由斜率和凸性，因 $y=(t/L)nL$，
$$
 F(t/L)-F(y)\le-\tfrac12\log n+1/\kappa-F(L).
$$
所以
$$
 \partial_\kappa\log\rho_\kappa
 =F(y)-F(L)+F(n)-\log n-F(t/L)
 \ge F(n)-1/\kappa-\tfrac12\log n\ge0 .
$$

**覆盖性。** $uv<4/25$ 蕴含 $t<2/5,\ w<1/5$。固定 $t$，令 $L$ 从 $\sqrt{3t/2}$ 增至 $4/5$，$n=3t/(2L^2)$。起点 $w_\kappa=0$，终点 $w_\kappa\ge w_3$。若 $t\le17/50$，终点 $n<4/5$，故
$w_3\ge[(4/5)^3-(17/50)^3][1-(4/5)^3]>1/5$。
若 $17/50<t<2/5$，有 $w(1-w)<(4/25-(17/50)^2)/(1-4/25)^2<(7/100)(93/100)$，故 $w<7/100$；终点 $n<15/16$，$w_3\ge[(4/5)^3-(2/5)^3][1-(15/16)^3]>7/100$。由连续性可在开域中取所需参数。此时 $w_3\le w_\kappa=w\le1/2$，所以
$$
 b_3=\frac52[t^2+w_3(1-w_3)(1-t^2)^2]\le b .
$$
因此图 B 只需在移位 $b_3$ 验证，再用 (5)；移位乘积在实际两行恰为 $uv$。

## 4. 整数证书

脚本 [check_r10.py](check_r10.py)，复现 <code>python3 -BI check_r10.py</code>，Python 3、SymPy、NumPy；开启断言。所有运算为有理数或任意精度整数，NumPy 只用 object 张量；没有数值取样和浮点舍入。

对图 A 置 $X=t,\ Y'=(y-t)/(1-t)$，图 B 置 $X=5L/4,\ Y'=n$，均在开单位方形。第三变量 $U_0=\chi-1\ge0$。图 A 的移位 $2/5$，图 B 的移位 $b_3$，记为 $N/D$，图 B 用 (7) 的 $w_3=B/C$ 取 $D=2C^2,\ N=5(B+(C-B)t^2)(C-B+Bt^2)$。由线性，只验
$$
 f_0=A_3 G_L,\qquad f_1=A_3 G_L+h B_3 G_y,
 \quad h=13/10\ \text{(A)}\quad\text{或}\quad h=1\ \text{(B)} .
$$
这是算子势的一阶变分的代数夹逼；(6) 视 $j$ 所取公共测度相同，因而各 $\chi$ 下可以使用同一权比。

对 $G_j$ 单独清分母，$d_j(z)=z^2+\chi j z+j^2$，置
$$
 P_j(z)=\frac{(z^2+N/D)d_j(z)\Pi_{G_j,N/D}(z^2)}{(z-1)^2(z-t)^2}.
$$
两个双零说明为至多四次多项式。程序以 $T_j=2(1+t)^3d_j(1)^2d_j(t)^2$ 乘 $q_{G_j}$，以 $2(1-t^2)Dt^3T_j$ 乘 $P_j$；<code>check_identities</code> 直接重建双节点恒等式，移位次数至多三，故检验四值足够。再将两项按 $f_i$ 合并，$P_L$ 乘 $d_y$，$P_y$ 乘 $d_L$，通分后总乘 $z+1$（A）或 $(z+L)(z+t)$（B）。这些附加因子在 $z\ge0$ 严格正。需验 $q_{f_i}$ 与所有 $z$ 系数均正。

对每个待验式清正有理分母，除去共同的 $X,Y'$ 正单项式（不除 $U_0$ 因子），按剩余次数 $n_1,n_2$ 作
$$
 (1+v_1)^{n_1}(1+v_2)^{n_2}
 F\big(v_1/(1+v_1),v_2/(1+v_2),U_0\big).
$$
脚本用二维二项变换检查全部系数非负，且每式在 $U_0^0$ 处至少一个系数严格正。因为 $v_1,v_2>0$，即使 $\chi=1$ 也给严格正性。实跑按 A0、A1、B0、B1 分别是 17,505、26,589、183,788、216,584 个整数控制项，共 **444,466** 项。由此得 (4)，正混合后得 (1)。

## 5. 等号与极值

若 (1) 取等，U57 (7) 的非负能量之和为零。对 $PYP$ 正谱基向量，其谱分布按 U58 §2.3 缩放至一次矩 $u$ 后，由 (4) 严格性必只支于 $1,r$；零向量方向用 PSD 消去。故 [U58 §3](U58-two-sided-window.md) (5) 右端为零，该消元只用 $r>0$ 而与 $q$ 无关。等价地，$P$ 的每个谱基展开项只耦合同谱或谱比 $r$ 的点，因为 $P$ 是这批基向量的秩一投影之和。于是 $A$ 的非对角耦合谱比均为 $r^{2/q}$，与 $H$ 相同，$\mathcal C/\mathcal W$ 逐对取同一值，给 $\mathcal C(A)=\mathcal C(H)$。

在上界极值中，$p=2q/(q-1)$、$Q=TT^*,\ S=C_p(T)C_p(T)^\top,\ \|S\|_s=1,\ \gamma=\|Q\|_s>1$，取 $A=(Q/\gamma)^{1/(q-1)}, H=S^{1/(q-1)}$。逐行伸缩后用全局最优性即为定理假设，$H$ 正定且有非零交叉见 U57 §6。$3<q\le4$ 时 U04 给 $\Delta=\mathcal C(A)-\mathcal C(H)>0$，故 (1) 严格。U51 (2) 排除三条独立射线，U51 (3) 给两列失配必要条件。$q=3$ 仅留一般谱比较，不把 $p<3$ 的极值引理当作端点论证。
