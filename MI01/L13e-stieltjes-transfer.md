# L13e：两个非交换正矩阵的严格 Stieltjes 比较

这是近正交真下界的独立辅助引理，不单独声称原猜想。只需实 $t\ge3$，不取整。结论没有矩阵阶数依赖。记 $\theta=1/t,\ \eta=1-\theta$，
$$
 R(y)=\frac{1-y}{1-y^\eta},\quad Z(y)=\frac{1-y^{1+\theta}}{1-y},
 \quad v(y)=y^\theta,\quad h(y)=\frac1{R(y)-1}.
$$
在 $y=1$ 都连续取值。取 $0<u\le1,\ 0<\sigma\le1$，令
$$
 w=u/\sigma,\quad z=1+\frac1{h(u)+1/w},\quad d=\frac{z^{1-t}}{t(z-1)^2},
 \quad \beta=-h'(u)/d,\qquad \gamma=w^{-2}/d ,
$$
$$
 Y_0=\beta u+\gamma w,\quad
 \alpha=z^t-Y_0,\quad f(y)=\frac1{(\alpha+y)^\theta-1}.
$$
则 $\alpha>1,\ \beta+\gamma>1$，且任意同阶正定矩阵 $J,W$ 满足
$$
 W\succeq J,\quad Y=\beta J+\gamma W
 \quad\Longrightarrow\quad
 h(J)+W^{-1}\succeq f(Y)+c\,(Y-Y_0 I)^2(I+Y)^{-2-\theta}.
 \tag{1}
$$
$c>0$ 对上述参数任意紧子集一致。**不要求** $J,W$ 交换。亦可让 $u$ 略超出 $1$，超出量按紧集选定。下文标量加矩阵均隐含单位阵。

## 1. 两个切点常数

设 $r=R(u),\ b=R'(u),\ z_*=Z(u)$。有 $b>0$。由 $w\ge u$ 和直接代入，
$$
 z\ge 1+\frac1{h(u)+1/u}=z_* .
$$
令 $a=u^{-1/t},\ K=t-1,\ G=G_K(a)=(a^K-1)/(a-1),\ g=G+\sigma a^K$，则
$h(u)=aG,\ z=1+1/(ag)$。视 $\sigma$ 为固定量，$z^t=u f_\sigma(1/u)$，其中 $f_\sigma$ 如 [L13d](L13d-signed-zero-neighborhood.md) §1。对 $u$ 求导，左边为 $\beta+\gamma/\sigma$，所以
$\alpha=z^t-u(\beta+\gamma/\sigma)=f_\sigma'(1/u)>1$。

还需证明
$$
 t z_*^{t-1} b>1+b. \tag{2}
$$
写 $M=1-\lambda+\lambda u,\ 0\le\lambda\le1$，$\mathbb E_j$ 表示权 $M^j d\lambda$ 的归一均值。由
$R(u)^{-1}=\eta\int_0^1 M^{-\theta}d\lambda,\ Z(u)=(1+\theta)\int_0^1 M^\theta d\lambda$，
设 $L=\mathbb E_{-\theta}(\lambda/M)$，则
$$
 b=\theta rL,\quad Z'/Z=\theta\mathbb E_{\theta}(\lambda/M)\le\theta L,\qquad
 -b'/b=(1+\theta)\mathbb E_{-\theta}[(\lambda/M)^2]/L-2\theta L .
$$
中间不等式是 $M^{2\theta}$ 递减、$\lambda/M$ 递增的协方差号。变量 $\lambda/M$ 在 $\mathbb E_{-\theta}$ 中的密度正比于 $(1+(1-u)x)^{\theta-2}$，支撑 $[0,1/u]$。递减密度是从零出发的均匀分布的混合（按密度的负导数乘 $x$ 及末端余量分解），故二阶矩至少为 $4L^2/3$。于是 $-b'/b\ge(4-2\theta)L/3$。在 $b>\theta/\eta$ 时 (2) 显然；在 $b\le\theta/\eta$ 时
$$
 \frac{d}{du}\log\frac{t Z^{t-1}b}{1+b}
 \le \eta L-\frac{4-2\theta}{3(1+b)} L<0.
$$
此区域因 $b$ 递减而到达 $u=1$，在那里 $b=\theta/(2\eta)$，只须 $(1+\theta)^{t-1}>2-\theta$。事实上 $(1+\theta)^t\ge(4/3)^3>2+\theta-\theta^2$，用 $\log(1+\theta)/\theta$ 递减。得 (2)。现取 $\lambda_0=(z-1)/(r-1)$，由定义
$$
 \beta+\gamma=t z^{t-1}\big[\lambda_0^2 b+(1-\lambda_0)^2\big]
 \ \ge\ t z_*^{t-1}b/(1+b)>1 .
 \tag{3}
$$

## 2. 一个只有五个正根的广义多项式

对严格凹的 $F$ 记
$$
 \mathcal T_F(y;s)=F(y)+
 \frac{(F(y)-F(s))^2}{F'(s)(y-s)-(F(y)-F(s))}
$$
在 $y=s$ 按二阶延拓。我们证明
$$
 \mathcal T_R(y;u)\ \le\ \mathcal T_v(y;z_*^t)
 \qquad(y\ge0,\ 0<u\le1). \tag{4}
$$
$R$ 的严格凹性也可由 $R(y)^t=f_0(y)$ 和 L13d (2) 直接得出。先取 $0<u<1$。置
$$
 a_0=r-ub,\ A_0=r+ub,\ c_0=\eta z_*,\ C_0=(1+\theta)z_*,\
 d_0=\theta z_*^{1-t},\ x=y^\theta,
$$
$$
 L=a_0+by,\ M=A_0-by,\ l=c_0+d_0y,\ m=C_0-d_0y.
$$
恒等式 $\mathcal T_R=(r^2-MR)/(L-R)$，同理 $\mathcal T_v=(z_*^2-mx)/(l-x)$，表明以下广义多项式的符号应为 $y-1$：
$$
 D(y)=(z_*^2-mx)\{L(y-x)-x(y-1)\}
       -\{r^2(y-x)-Mx(y-1)\}(l-x).
$$
确切地，$D=(y-x)(L-R)(l-x)(\mathcal T_v-\mathcal T_R)$，故 $y=1,u,z_*^t$ 分别至少为一、二、二重正根。展开后 $y^3x$ 项相消，可能的幂按顺序只有
$$
 x,\ x^2,\ y,\ yx,\ yx^2,\ y^2,\ y^2x,\ y^2x^2 .
$$
只须核对第 $1,3,6$ 个系数依次为 $-,+,+$：

* 首项系数为 $(1-a_0)z_*^2+(r^2-A_0)c_0$。除以 $z_*$ 后，令 $H=u^\theta$，直接化为
$$
 \frac{u H}{(H-u)^2(u-1)}
 \big[\theta^2(1-u)^2-u(H+H^{-1}-2)\big]<0,
$$
因 $\sinh(\theta s)<\theta\sinh s$，$s=-(\log u)/2>0$。
* 第三项系数为 $z_*^2 a_0-r^2 c_0$。由首项符号，它大于 $z_*[z_*-\eta A_0]$。同一双曲正弦不等式给
$z_*/r=(1-u^{1+\theta})(1-u^{1-\theta})/(1-u)^2\ge1-\theta^2$。
又 $ub/r=\theta\mathbb E_{-\theta}(u\lambda/M)<\theta$。故严格正。
* 第六项系数为 $z_*^2 b-r^2 d_0$。上式中 $R^t=f_0$ 严格凹，故
$t b r^{t-1}\ge t R'(1)R(1)^{t-1}=1/(2\eta^t)$。于是
$$
 \frac{z_*^2 b}{r^2 d_0}
 \ge\frac{(1-\theta^2)^{t+1}}{2\eta^t}
 =\frac{(1-\theta^2)(1+\theta)^t}{2}
 \ge\frac{8}{9}\frac{(4/3)^3}{2}>1.
$$

因此符号变化至多 $1+2+2=5$，忽略零系数。广义 Descartes 规则给出至多五个正根（计重）：除以最低幂再求导，若首两系数同号，函数从首项极限起先向远离零方向走，有正根时在首个根之前还须有一个驻点；若异号用普通 Rolle，归纳即得。已列五根遂恰尽，$D$ 在 $y\downarrow0$ 为负，只有 $1$ 处变号，故 (4) 对 $y>0$ 成立，在三个特殊点用连续性。令 $y\downarrow0$ 或 $u\uparrow1$ 补齐端点。

## 3. 余差按 Stieltjes 结构合并

先注意 $\mathcal T_v(y;s)$ 对两个正自变量均严格递增。由 $v(y)=\int_0^\infty y/(y+\lambda)\,d\mu(\lambda)$，$d\mu=(\sin\pi\theta/\pi)\lambda^{\theta-1}d\lambda$，记
$$
 D_j=\int\frac{\lambda\,d\mu(\lambda)}{(y+\lambda)(s+\lambda)^j}.
$$
则 $\mathcal T_v=v(y)+D_1^2/D_2$，对 $s$ 的导数由 $D_1D_3>D_2^2$ 为正；又
$\mathcal T_v=v(s)-v'(s)(y-s)+v'(s)^2/D_2$，对 $y$ 的导数由
$(-\partial_y D_2)v'(s)>D_2^2$ 为正。两式都是严格 Cauchy–Schwarz。于是由 (3)、(4)，对 $y\ge0$
$$
 \frac1{\mathcal T_R(y;u)-1}
 -\frac1{\mathcal T_v(\alpha+(\beta+\gamma)y;z^t)-1}
 \ \ge\ c_1(1+y)^{-\theta}. \tag{5}
$$
确实两个分母均正（$y=0$ 用 $\mathcal T_R(0;u)>1$），任意有界区间差严格正；无穷端两分母除以 $y^\theta$ 分别趋于 $1$ 和 $(\beta+\gamma)^\theta>1$，均在紧参数集上一致。这也表明只要用连续性保留 $\alpha>1,\ \beta+\gamma>1$ 和 (5)，可在 $u=1$ 之外多取一个小邻域。

$g=h,f$ 均有正 Stieltjes 表示 $g(y)=\int(y+\lambda)^{-1}d\nu_g(\lambda)$。简述证明：上半平面 $R$ 由 §1 的倒数积分有正虚部，故 $h$ 有负虚部；$f$ 同理。沿负实轴作 Cauchy 割线，密度 $-\operatorname{Im}g(-\lambda+i0)/\pi$ 非负。$h$ 在零端 $O(|y|^{-\eta})$，无穷端 $O(|y|^{-\theta})$；负实轴的非零上边界 $R$ 严格有正虚部。$f$ 另有简单极点 $1-\alpha$，加质量 $1/\theta$ 于 $\lambda=\alpha-1$，支点 $-\alpha$ 附近有界，无穷端同阶。故割线公式成立。

对 $h,f$ 分别取中心 $s=u,Y_0$，令 $d_g=-g'(s)>0$、$g_2(y)=g[y,s,s]$ 为二阶差商，
$$
 g_2(y)=\int\frac{d\nu_g(\lambda)}{(y+\lambda)(s+\lambda)^2},\qquad
 \mathcal L_g(y)=d_g^2/g_2(y)-d_g y .
$$
则 $\mathcal L_g$ 是算子单调递增的。事实上记 $d\omega=(s+\lambda)^{-2}d\nu_g$，其质量 $d_g$。对 $B\succ0,\ H\succeq0$，积分平方给
$$
 \int(B+\lambda)^{-1}H(B+\lambda)^{-1} d\omega
 \ \succeq\ g_2(B) H g_2(B)/d_g,
$$
所以 $\mathcal L_g$ 沿任意正方向导数半正定。另有恒等式（直接通分）
$$
 g(s)-d_g s-\mathcal L_g(y)
 =g(y)-\frac{(g(y)-g(s))^2}{g(y)-g(s)+d_g(y-s)}
 =\frac1{\mathcal T_{1+1/g}(y;s)-1}.
$$
注意 $d_f=d,\ d_h=\beta d,\ w^{-2}=\gamma d$，以及
$f(Y_0)-dY_0=h(u)-d_h u$。由 $Y\succeq(\beta+\gamma)J$、(5) 与单调性，
$$
 \begin{aligned}
 d^2\{f_2(Y)^{-1}-\beta^2 h_2(J)^{-1}-\gamma^2 w^2 W\}
 &=\mathcal L_f(Y)-\mathcal L_h(J)\\
 &\succeq c_1(1+J)^{-\theta}\succeq c_1(1+Y)^{-\theta}.
 \end{aligned}\tag{6}
$$
末步由负分数幂的 Stieltjes 表示和 $Y\succeq J$。

写 $\Delta J=J-u,\ \Delta W=W-w,\ \Delta Y=Y-Y_0$。对 (1) 左侧减 $f(Y)$ 在三个标量中心精确展开，常数、一次项抵消，余
$$
 \Delta J h_2(J)\Delta J+w^{-2}\Delta W W^{-1}\Delta W
           -\Delta Y f_2(Y)\Delta Y .
$$
前两项分别对 $\beta f_2(Y)\Delta Y$、$\gamma f_2(Y)\Delta Y$ 配平方（即 $D^*H D\succeq D^*B+B^*D-B^*H^{-1}B$），得下界为 (6) 的花括号被 $f_2(Y)\Delta Y$ 两侧夹乘。因为 $f_2(y)\gtrsim(1+y)^{-1}$（例如用已述正极点质量），即为 (1)。证毕。

**边界。** 把 $u\le1$ 改成任意 $u>0$ 不是本证的推论。譬如 $t=3,\ u=8$ 时 $R(u)=7/3,\ R'(u)=2/27$，$Z(u)=15/7$；(4) 在 $y=0$ 两侧分别为 $17/5$ 和 $45/14$，方向相反，不得仅以延拓为由放开整个参数半轴。这里的约束是对辅助矩阵比较的限制，绝非对原题的反例。
