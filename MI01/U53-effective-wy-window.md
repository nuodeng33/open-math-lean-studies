# U53：$8/3\le p<3$ 上的全角谱窗；一次单峰核比较

**定理。** 对任意固定有限两行输出上限、允许任意有限列数与相容矩形块，设 [G04](G04-global-extremal-pencils.md) 的严格全局上界极大值 $\gamma>1$ 有三条独立的标量列外积，或有两列且 [U07](U07-two-column-curvature.md) 的失配满足 $2(g_{\rm mis}/S_{12})^2\le c$，其中 $c$ 是 [U51](U51-wigner-yanase-support.md) 对 $B$ 的切线系数。记 $p\in[8/3,3),\ s=p/2,\ q=p/(p-2),\ S=C_p(T)C_p(T)^T,\ B=S^{1/(q-1)}$。则
$$
 \boxed{\quad
 \frac{\lambda_{\min}(S)}{\lambda_{\max}(S)}
          <(17/25)^{8/p} .\quad}                                      \tag{1}
$$
两列条件在 $|g_{\rm mis}|\le\sqrt{23/24}\,S_{12}$ 时自动成立，$p=8/3$ 时可取 $|g_{\rm mis}|\le S_{12}$。不限制两行相对方向；取等也排除。本稿给出 [U52](U52-quartic-angular-window.md) 的另一证明和连续扩展，不依赖其代数证书。这里只约束严格全局极值，未解决小谱比、大失配，也不是任意具有指定谱比的输入定理。经典证明附有理证书，非 Lean。

## 1. 从谱窗到一条标量切势

$3<q\le4$；沿 U51 记 $e=q-3$。当 $0<e<1$，其凸曲线的最大斜率在 $z\downarrow0$，将 U51 的三增量展开到五次，得
$$
 \max F_T'=\frac{e(1-e)(e+13)}{30(1+e)}
       \le (3-2\sqrt2)\frac{14}{30}<\frac1{12}.
$$
确实 $e(1-e)/(1+e)$ 最大值为 $3-2\sqrt2$。故 $c=2-F_T'>23/12$。在 $q=4$ 有 $c=2$。这样三射线及所列两列情形均有 $\mathcal W(A)\le\mathcal W(B)$，其中 $X=TT^*/\gamma,\ A=X^{1/(q-1)}$。

取 $P$ 为较短行投影。将 $X,S$ 同除以 $\lambda_{\max}(S)$ 并相应更新记号。令
$$
 m=2/s=4/p\in[4/3,3/2],\quad n=2-m,\quad
 r=(\lambda_{\min}(S)/\lambda_{\max}(S))^{s/2},\quad
 a=17/25,\quad r_0=a^2 .
$$
反设 $1>r\ge r_0$，即原谱比不小于 $a^{4/s}=a^{8/p}$。严格极值保证 $S\succ0,\ S_{12}>0$，故 $S^{s/2}$ 的两谱点为 $1,r$，在 $P$ 上的分布为 $\nu_0=w\delta_1+(1-w)\delta_r,\ 0<w\le1/2$。定义
$$
 \begin{aligned}
 f_y(x)&=x^m(x^n-y^n)/(x^m-y^m),\qquad
 h(x,y)=y^m f_y(x),\\
 D&=w+(1-w)r^m,\qquad L^m=1+r^m-D,\quad
 b=r^m/L^m,\qquad C=D-b\ge0,\\
 f_0(x)&=2w f_1(x)+2(1-w)r^m f_r(x),\\
 p_-(x)&=x^m,\qquad p_+(x)=b x^n+C f_L(x).
 \end{aligned}                                                       \tag{2}
$$
$h$ 连续延拓，$f_0$ 下标特指混合函数，不是取 $y=0$。只须选定符号并构造
$$
 \Pi(x)=f_0(x)+\theta p_\pm(x)+a_1 x+a_2 x^2+a_0,\quad
    \theta\ge0,\quad a_1<0,                                         \tag{3}
$$
在 $1,r$ 各有双零，在其余 $x\ge0$ 严格正。

为完整说明，此处 $x$ 是 $X^{s/2}$ 的谱变量。$H_G(x^m,y^m)=h(x,y)$，其中 $H_G$ 为 [R02](R02-compression-potentials.md) 的正定核，正性来自分数幂的一次差商积分。设 $\lambda=-a_1/(2\int x\,d\nu_0)>0$。取 $\operatorname{ran}P$ 上 $PX^{s/2}P$ 的谱基，其各方向谱分布为 $\nu_j$。展开 $P$ 后，核 $h(x,y)-\lambda xy$ 的异向量项非负，因为负项的非对角一次矩为零。在 [U04](U04-three-column-curvature.md) 的共同质量 $M=\operatorname{tr}PX^s=\operatorname{tr}PS^s$ 下，其投影二次和为
$$
 (s-1-\lambda)M-\mathcal D_s(X)+\lambda\mathcal W(A)
 \le (s-1-\lambda)M-\mathcal D_s(S)+\lambda\mathcal W(B).
$$
两侧再加 $a_2 M+\mu U_\pm$，其中 $U_\pm$ 是 R02 (2) 的压缩迹，$\mu=\theta/(sD^{s-1})$ 或 $\theta/s$ 分别对应负号、正号。由 $\|P_i XP_i\|_s<S_{ii}$ 两侧均可用。按 R02 (6)–(9)，$U_\pm$ 分别下界于 $\sum_j V_\pm(\nu_j)$，这里 $V_\pm$ 对原变量 $x^m$ 使用，即负号为 $(\int x^m\,d\nu)^s$，正号用 $k_\nu(u)=\int x^m/(x^m+u)\,d\nu$。标量端取等。两者对概率权凸，其一阶项乘 $\mu$ 正是 $\theta p_\pm$。

所以左侧不小于 $\sum_j\mathcal E(\nu_j)$，右侧等于 $\mathcal E(\nu_0)$，其中
$$
 \mathcal E(\nu)=\iint(h(x,y)-\lambda xy)\,d\nu(x)d\nu(y)
                     +a_2\int x^2\,d\nu(x)+\mu V_\pm(\nu).
$$
(3) 即其在 $\nu_0$ 的一阶变分加常数。双零及伸缩给 $2\mathcal E(\nu_0)=\int x\Pi'(x)\,d\nu_0=0$。对非全零分布按同次伸缩到一次矩相同，负二次核在差分布上为零，故 $\mathcal E(\nu)\ge\int\Pi\,d\nu\ge0$，取等只可能支撑于两指定节点且权已定。因此原 $\nu_j$ 只能是 $\nu_0$ 的伸缩 $\xi_j\ge0$ 倍。由 $M$ 得 $\sum\xi_j^2=1$，于是
$\operatorname{tr}(PXP)^s\ge\sum_j(\xi_j^m D)^s=D^s$，矛盾。即使 $\theta=0$ 或斜信息取等也如此。

## 2. 负轴密度和两个线性泛函

令 $a_m=-\cos(\pi m)\in[0,1/2],\ c_m=-\sin(\pi m)/\pi>0$，定义
$$
 \psi_y(u)=\frac{u^2-y^2}{u^{2m}+2a_m u^m y^m+y^{2m}},
 \qquad d\omega(u)=\frac{u^m\,du}{(u+r)^2(u+1)^2}.
$$
对 $y>0$ 有
$$
 f_y(x)=c_m\int_0^\infty \frac{x}{x+u}\,u^{m-1}\psi_y(u)\,du.
 \tag{4}
$$
确实，在主支割平面 $x^m-y^m$ 只在 $x=y$ 有可去零点，$f_y(x)/x$ 在无穷端为 $O(|x|^{1-m})$，原点为 $O(|x|^{m-1})$。在负轴上岸 $\operatorname{Im} f_y(-u+i0)=\pi c_m u^m\psi_y(u)$，Cauchy 公式即给 (4)。$x^m$ 用同核将 $\psi$ 换成 $-1$ 并把 $x/(x+u)$ 替成 $x/(x+u)-x/u$，由 Beta 积分或直接伸缩得等式。所以下述消去一次项的运算均可统一处理。

记
$$
 J(f)=f'(r)+f'(1)-2\frac{f(1)-f(r)}{1-r},\qquad d(f)=f'(r)-f'(1).
$$
若 $f$ 是 $f_y$ 与 $x^m$ 的线性组合，$W$ 是 $\psi_y$ 与 $-1$ 的对应组合，直接算得
$$
 J(f)=c_m(1-r)^2\int W\,d\omega,\qquad
 d(f)=c_m(1-r)\int(2u+1+r)W\,d\omega .                              \tag{5}
$$
当 $J(f)=0$，存在唯一二次补项 $a_1x+a_2x^2+a_0$ 使 $\Pi$ 在 $1,r$ 各有双零，且 $2(1-r)a_2=d(f)$。由四阶差商余项，
$$
 \Pi(x)=-c_m(x-1)^2(x-r)^2\int\frac{W(u)}{x+u}\,d\omega(u).
 \tag{6}
$$
四阶差商取 $r,r,1,1,x$；核 $x/(x+u)$ 给 $-u/[(u+r)^2(u+1)^2(u+x)]$。所有积分收敛，含 $x=0$ 和有限的一次 $u$ 矩。

## 3. 全尺度区间的混合只有一个峰

对 $y\in[r,1]$ 的任意非零有限正混合 $\sum c_y\psi_y(u)$，有严格先增后减。写 $v=y/u,\ z=v^m,\ D_v=1+2a_m z+z^2$，则
$$
 u\psi_y'(u)=2u^{2-2m}F(v),\qquad
 F(v)=N(v)/D_v^2,\quad N=1-m+mv^2+a_m(2-m)z+a_m m z v^2+z^2 .
$$
$N$ 严格递增，唯一正根 $v_*\le1/2$，因 $1-3m/4+2^{-2m}\ge0$。用点表示对 $\log v$ 求导，则
$$
 \dot N-2mN=m(1-v^2)(2(m-1)-a_m(2-m)z).
$$
当 $v<1$，有 $\dot F>0$：若 $N\le0$ 直接成立；否则由此恒等式及 $\dot D_v/D_v\le m$ 得到。在 $v>1$，$\dot F/F>-4m\ge-6$。若同一 $u$ 有某项 $v>1$，则每个负项的 $v$ 均大于 $r_0>4/9$，故
$$
 \dot N\ge\tfrac83((4/9)^2+(4/9)^3)
    >6\big[\tfrac12-\tfrac32(4/9)^2-(4/9)^3\big]\ge 6|N|
$$
对负项成立，于是该项 $\dot F>6|F|$。所以 $\sum c_y F(y/u)$ 的任一零点处，对 $\log u$ 的导数严格负：无 $v>1$ 时由单调性（$v=1$ 处导数零，但不可能全为 $1$），有 $v>1$ 时负项对 $\sum c_y\dot F$ 的正贡献严格超过可能的负贡献。结合两端符号，零点唯一。这证明单峰性。

## 4. 协方差只需核查最小同尺度

以下对 $r_0\le r<1,\ r\le y\le1$ 证明
$$
             \operatorname{Cov}_{\omega}(u,\psi_y(u))>0,              \tag{7}
$$
协方差取归一概率。换元 $u=yv$，$\psi_y(yv)=y^{2-2m}\psi_1(v)$，新密度正比于
$$
        p(v)=v^m/[(v+r/y)^2(v+1/y)^2].
$$
它与最坏参考 $p_0(v)=v^m/[(v+1)^2(v+1/r_0)^2]$ 的比非增，因为 $r/y\le1,\ 1/y\le1/r_0$。

解释为何这足以传递**单峰函数**的协方差。对任一上述密度 $p$，定义
$$
 B_p(z)=\int_{u<z<v}(v-u)p(u)p(v)\,du\,dv .
$$
则 $\operatorname{Cov}_p(v,\psi_1(v))$ 与 $\int\psi_1'(z) B_p(z)\,dz$ 同号，由双样本公式和 Fubini（导数绝对可积，且有一阶矩）。当 $p/p_0$ 非增时，$B_p/B_{p_0}$ 也非增。事实上，它是在矩形 $u<z<v$ 上按 $(v-u)p_0(u)p_0(v)$ 计的 $(p/p_0)(u)(p/p_0)(v)$ 均值。增大 $z$ 时先提高 $v$ 的下限，再提高 $u$ 的上限，均不增加此均值：固定 $v$ 增大时 $u$ 的条件密度比正比于 $(v_2-u)/(v_1-u)$，随 $u$ 增，故非增函数的条件均值非增；固定 $u$ 增大时 $(v-u_2)/(v-u_1)$ 随 $v$ 增，另一方向同理。这里两步矩形均保持 $u<v$。条件均值比较也直接来自单调反协方差。由 $\psi_1'$ 前正后负，取峰点处的比作常数，即见参考端严格正便够。

参考对应 $r=y=r_0$。由 (5)，(7) 等价于
$$
 J(f_r)d(x^m)-d(f_r)J(x^m)>0 .                                       \tag{8}
$$
令 $b_*=r^m$，所需的两个值、两个导数依次为
$$
 f_r(r)=\frac{n r^2}{m b_*},\quad
 f_r(1)=\frac{1-r^2/b_*}{1-b_*},\quad
 f_r'(r)=\frac{n r}{m b_*},\quad
 f_r'(1)=\frac{(2-m r^2/b_*)(1-b_*)-m(1-r^2/b_*)}{(1-b_*)^2}.
$$
[check_U53.py](check_U53.py) 给出如下有限有理证书：将 (8) 左边乘正因子 $b_*mr(1-b_*)^2(1-r)/2$ 得多项式。写 $h=3/2-m\in[0,1/6]$，$L_0=-\log r_0=4\operatorname{atanh}(4/21)\in(0.7713,0.772)$，截断指数到三次并向上界余项得
$$
 b_*=a^3 e^{L_0h}=a^3\sum_{i=0}^3(0.7713h)^i/i!+v/1000,\quad 0\le v\le1 .
$$
代入 $h=X/(6(1+X)),\ v=Y/(1+Y)$，乘 $(1+X)^{11}(1+Y)^3$，得到 $12\times4$ 个系数，均大于 $4/10^7$。这同时包含闭端点（按权归一即为 Bernstein 型正组合）。因此 (8) 及 (7) 成立。

## 5. 统一符号与补行反射

先说明若
$$
 f=\sum c_y f_y+\delta x^m,\qquad c_y\ge0,\quad\sum c_y>0,\quad
 \delta\ge0,\quad J(f)=0,
$$
则其二次补项满足 (3) 的所有符号要求。由 (5)、(7)，$\int u W\,d\omega>0$，故 $a_2>0$。$f_y$ 严格递增，例如 $y^m f_y(x)=H_G(x^m,y^m)$ 的正积分表征立即给出，故 $a_1=-f'(1)-2a_2<0$。由 §3，$W$ 先负后正（$\delta=0$），或负正负（$\delta>0$）；正区不空因零质量。第一种情形在 (6) 中减去过变号点的常数即可得积分严格负。第二种情形从 $1/(x+u)$ 减去过两个变号点的割线，凸性给出与 $W$ 相反的符号；割线自身积分也严格负，因为斜率负且 $\int uW\,d\omega>0$。这对 $x=0$ 也成立，故除了双零外均严格正。

若 $J(f_0)\ge0$，取 $\theta=-J(f_0)/J(x^m)\ge0$，使用 $p_-$ 即可。否则用反射
$$
 \mathcal R f(x)=x^2 f(r/x)/r,\qquad
 J(\mathcal R f)=-J(f),\quad
 \mathcal R f_y=r^{m-1}y^{2-2m} f_{r/y},\quad
 \mathcal R x^n=r^{1-m}x^m .
$$
这些恒等式直接代入验证。因 $r/L\in[r,1]$，对应于 $\mathcal R p_+$ 的密度为
$$
 -b r^{1-m}+C r^{m-1} L^{2-2m}\psi_{r/L}(u)<0.
$$
确实 $\psi_y(u)\le y^{2-2m}$（$u\le y$ 显然，$u>y$ 用 $u^{2-2m}$），而
$$
 C/b=w(1-w)(1-r^m)^2/r^m\le (1-a^3)^2/(4a^3)<1.
$$
由 (5) 可取 $\theta>0$ 令 $J(\mathcal R(f_0+\theta p_+))=0$，故在反射侧得到所需势。再作 $\mathcal R$ 回去：双节点交换，正性保持，一次系数不变；零点 $x=0$ 处由反射侧二次系数严格正得到严格正值，因为其它非多项式项在无穷端均为 $o(x^2)$。这完成 (3)，进而证明 (1)。

证书复现：本目录运行 `python3 -I check_U53.py`（Python 3 + SymPy 1.14，启用断言）。两段检查均为有理数和多项式运算。
