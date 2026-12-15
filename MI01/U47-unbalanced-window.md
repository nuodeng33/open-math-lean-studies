# U47：双曲率迫使三射线的行失衡有一致正下限

**结论。** 固定 $2<p<3$ 及紧集 $\mathcal I\subset(0,1)$。有 $\epsilon=\epsilon(p,\mathcal I)>0$，不依赖维数、最小正谱值或列权。若 [U04](U04-three-column-curvature.md) 的上界严格全局极值有三条线性无关的标量列外积，且其归一化 $B=S^{1/\kappa}$ 的小大谱比在 $\mathcal I$，则
$$
 c:=\frac{|B_{11}-B_{22}|}{\lambda_{\max}(B)-\lambda_{\min}(B)}
 =\frac{|S_{11}-S_{22}|}{\lambda_{\max}(S)-\lambda_{\min}(S)}
 \ \ge\ \epsilon . \tag{1}
$$
这把 [U43](U43-mass-curvature.md) 的等行长排除扩成一个任意维开邻域。只使用其 (5) 三条谱比较及行质量等式，故也适用于 [U07](U07-two-column-curvature.md) 的 $g=0$ 两列情形。**不是**任意等行长输入的比较，不假设一般两列有 $g=0$；不声称对谱比趋零或一有统一半径。经典证明，未 Lean。

## 1. 谱差上的三个窗口

沿用 U43，$q=\kappa+1,\ \rho=A^q,\ \sigma=B^q$，二者迹一。换行使
$$
 J=2P-I,\qquad J^*=J,\quad J^2=I,\qquad m=\operatorname{tr}\rho J=c\,g,\qquad
 L=\log\frac{\lambda_{\max}(\sigma)}{\lambda_{\min}(\sigma)},\quad
 g=\tanh(L/2)>0 .
$$
这是 U04 的行质量等式及标量二阶对角化。记 $s_0=1-c^2$，只需考虑 $0\le c\le1/2$。$L$ 在正轴紧子集内。下文隐常数只依赖题设两项。

在 $\rho$ 的谱基写其特征值为 $t_i$，$x_{ij}=\log(t_i/t_j)$；恰一个为零时取相应无穷，两者为零时约定 $x_{ij}=0$。定义偶函数的积分
$$
 \langle f\rangle=\sum_{i,j}t_i |J_{ij}|^2 f(x_{ij}),\qquad \langle1\rangle=1 .
$$
置 $z(x)=\tanh^2(x/2)$，$F=f_{1/q}\circ z,\ G=f_{1-1/q}\circ z$，其中 $f$ 是 U43 的函数。重谱和补零不会影响 $F,G$ 的积分。对不同谱值 $J_{ij}=2P_{ij}$，因此 U43 (5) 给
$$
 \langle F\rangle\le s_0F(L),\qquad
 \langle G\rangle\ge s_0G(L) . \tag{2}
$$
$G=\psi(F)$，$\psi$ 在内点严格增且二阶导严格负。用
$$
 T(x)=G(L)+\psi'(F(L))(F(x)-F(L))-G(x)
$$
表示切线差。它仅在 $\pm L$ 为零，在该两点有严格二次零；$T_0=T(0)>0$，$T(x)=T_0+O(x^2)$ 于零。由 (2)
$$
 c^2 T_0-\langle T\rangle
 =\psi'(F(L))(s_0 F(L)-\langle F\rangle)
       +\langle G\rangle-s_0G(L)\ge0. \tag{3}
$$

取小常数 $0<\ell<\inf L/20$。选光滑实窗 $h,e$，值域 $[0,1]$，分别支撑在 $|x|\le\ell,\ |x-L|\le\ell$，$h$ 偶且 $h(0)=1,\ 1-h=O(x^2)$；$e=1$ 于 $|x-L|\le\ell/2$。可使
$$
 T(x)-T_0 h(x)^2\ \gtrsim\
 \min(1,x^2,(x-L)^2,(x+L)^2). \tag{4}
$$
确实在零附近取 $h=\exp(-C x^2)$ 乘以等于一的局部光滑截断，先取 $C$ 足够大再缩小窗；其余由严格性、包括无穷端点在内的紧性得到。可取 $h$ 固定、$e$ 为固定窗的平移。

令
$$
 H_{ij}=h(x_{ij})J_{ij},\qquad E_{ij}=e(x_{ij})J_{ij},\qquad
 D=J-H-E-E^* .
$$
写 $\tau(X)=\operatorname{tr}\rho X$，$|X|_\rho^2=\tau(X^*X)$，并用 $\|X\|_\rho=\max(|X|_\rho,|X^*|_\rho)$。令
$$
 \delta=c^2-\tau(H^2).
$$
因 $\tau(H^2)=\langle h^2\rangle$，(3)(4) 给 $\delta\ge0$，(4) 右侧的积分是 $O(\delta)$，且 $\langle F\rangle=s_0F(L)+O(\delta)$。若 $\delta=0$，全部正权谱差仅在 $0,\pm L$，且非零差总质量为 $s_0$。此时 U43 (5) 的第三条严格比较变成等号，矛盾。因此
$$
 0<\delta\le c^2 . \tag{5}
$$

## 2. 加权范数和一阶矩

称由 $H,E,E^*,I$ 作有限次和、积、伴随所得的阵为局部阵，也允许下文指定的光滑带窗乘子；只用统一有界的系数和有界个数的运算。每个局部阵在算子范数下一致有界，保持正谱与零谱分块，在正谱块上被 $\rho^{1/2}$ 或 $\rho^{-1/2}$ 相似变换后仍一致有界。事实上对光滑紧支撑窗 $f$，其 Schur 乘子在正谱块上由 $\rho^{iu}(\cdot)\rho^{-iu}$ 对 Fourier 系数积分给出；范数受 Fourier 变换的 $L^1$ 范数控制。相似变换只将窗改为 $\exp(\pm x/2) f(x)$，这些窗及平移族都满足一致界。零谱块只涉及 $f(0)$。这也说明 $D$ 的普通算子范数有界。

从而任意局部阵左、右乘对 $\|\cdot\|_\rho$ 一致有界：右乘时在 $X\rho^{1/2}$ 后插入正谱块上的相似变换，伴随同理。$|\tau(XY)|\le |X^*|_\rho |Y|_\rho$。故迹中若有两个 $\|\cdot\|_\rho$ 小的因子、其余皆为局部阵，则受两小量之积控制。$D$ 未必局部，但 $\|D^2\|_\rho\le\|D\|_{\rm op}\|D\|_\rho$。

令 $\partial X$ 为正谱块逐项乘 $x_{ij}$ 的对数交换子，零谱块置零，仅对局部阵使用。由 (4) 及窗的定义，
$$
 \|D\|_\rho+\|\partial H\|_\rho+\|\partial E-LE\|_\rho
 \lesssim\sqrt\delta . \tag{6}
$$
对 $E^*$ 对应中心为 $-L$。置 $r=\exp(-L)$，有
$$
 E\rho=\rho(rE+W),\qquad E^*\rho=\rho(r^{-1}E^*+W'),\qquad
 \|W\|_\rho+\|W'\|_\rho\lesssim\sqrt\delta . \tag{7}
$$
例如 $W$ 的窗为 $(e^{-x}-r)e(x)$，是局部阵。下文循环移项均保留这些误差。

设
$$
 U=EE^*,\quad V=E^*E,\quad T_1=U+V,\quad Z=U-V .
$$
有
$$
 \tau(T_1)=s_0+O(\delta),\qquad
 \tau(Z)=g s_0+O(\delta),\qquad \tau(WE^*)=O(\delta). \tag{8}
$$
第一式因 $h^2+e(x)^2+e(-x)^2=1$ 在三个中心成立，差由 (4) 右侧的常数倍控制。对第二式，按 $x_{ij}>0$ 合并次序，$\tau(Z)$ 是两侧 $E$ 窗总质量以 $\tanh(|x|/2)$ 加权的积分。先将 $F$ 在两个 $E$ 窗外的贡献用 (4) 控到 $O(\delta)$（零附近 $F=O(x^2)$）；由 $\langle F\rangle=s_0F(L)+O(\delta)$ 和第一式，两个窗内 $|x|-L$ 的带权一阶矩为 $O(\delta)$，因为 $F'(L)>0$ 且二次余项已受控。对 $\tanh(|x|/2)$ 同样展开即得。最后由 (7)，$\tau(WE^*)=\tau(V)-r\tau(U)=O(\delta)$，因 $g=(1-r)/(1+r)$。

## 3. 单个坏因子不会在线性阶泄漏

记 $O_\rho(a)$ 为 $\|\cdot\|_\rho\lesssim a$。展开 $J^2=I$ 并分别选取谱差中心 $0,L,2L$ 周围半径 $2\ell$ 的分量，得
$$
 H^2+T_1-I=O_\rho(\sqrt\delta),\qquad
 HE+EH=O_\rho(\sqrt\delta),\qquad E^2=O_\rho(\sqrt\delta). \tag{9}
$$
这是因为局部带相乘时中心相加，三个正负带的二次积在不同中心之间互不重叠。含 $D$ 各项由 (6) 控制；在加权平方和上截取任意谱差集合均不放大。零谱同样符合此约定。

关键是最后两项在相关迹中有更强界：
$$
 \tau(UV)=O(\delta),\qquad
 \tau((HE+EH)E^*)=O(\delta). \tag{10}
$$
第一式用 $UV=E(E^*)^2 E$，将末尾 $E$ 移到 $\rho$ 前后用 (7)，主项成 $r\tau(E^2(E^*)^2)$，误差是 $\tau(W E(E^*)^2)$，均由 (9) 得所需界。$\tau(VU)$ 是其共轭。

第二式在 $\tau(J^2 E^*)=0$ 中展开。无 $D$ 的部分恰为所求，双 $D$ 由加权 Cauchy 为 $O(\delta)$。以下详核线性项：

* $H D E^*,D H E^*$ 的迹：若 $H,E^*$ 两个谱差都在离各自中心 $\ell/5$ 内，所需 $D$ 谱差落在 $e=1$ 的内窗，故该项为零。至少一者在外时，其加权范数为 $O(\sqrt\delta)$，与 $D$ 合用即足。这里可用光滑内窗截断：在 $\ell/10$ 内为一，支撑在 $\ell/5$ 内，故其余因子保持局部有界。
* $E^*D E^*,D(E^*)^2$ 的迹：第二项直接用 (9)；第一项移末尾 $E^*$ 并用 (7)，变成 $r^{-1}\tau((E^*)^2D)+\tau(W'E^* D)$，也足够。
* $E D E^*,D E E^*$ 的迹：同样移项后只须控制 $\tau(DU),\tau(VD)$。$U,V$ 带宽 $2\ell$、中心零，且 $\|\partial U\|_\rho+\|\partial V\|_\rho\lesssim\sqrt\delta$，由 (6) 的乘积法则。$D$ 在 $|x|\le2\ell$ 上的窗为 $1-h(x)=O(x^2)$，故该带内把 $D_{ij}$ 除以 $x_{ij}$（零点置零）后的加权范数亦为 $O(\sqrt\delta)$。迹内移一个 $x_{ij}$ 因子给另一矩阵，再用 Cauchy 即得。

带中含正、零谱之间的项不参与任何单 $D$ 迹，因为其他局部因子保持两块。这证明 (10)。

## 4. 平方残差吸收

令
$$
 \beta=c/s_0,\qquad Y=H-\beta Z,\qquad
 N=\tau(Y^2),\qquad d=\sqrt{N+\delta}.
$$
以下不以 $d$ 小为先决条件。$Y=O_\rho(d)$，全部新局部阵仍一致有界。由 (9)，$UV,VU=O_\rho(\sqrt\delta)$，所以
$$
 Z^2=T_1^2+O_\rho(\sqrt\delta),\qquad
 I=T_1+\beta^2T_1^2+O_\rho(d),\qquad T_1=s_0 I+O_\rho(d). \tag{11}
$$
中式用 $H^2=\beta^2 Z^2+O_\rho(d)$；末式用 $s_0+\beta^2 s_0^2=1$，且 $t+\beta^2 t^2$ 在非负轴的差商至少为一，取单阵函数的平方后对 $\rho$ 取迹即可。由 $UE= T_1 E-VE$ 及 $VE=E^*E^2=O_\rho(\sqrt\delta)$，
$$
 UE=s_0 E+O_\rho(d),\qquad HE^*=-c E^*+O_\rho(d). \tag{12}
$$
后式因 $UE^*=E(E^*)^2=O_\rho(\sqrt\delta)$，故 $ZE^*=(2U-T_1)E^*$。

由 (8)(10)(11)，
$$
 \tau(T_1^2)=s_0^2+O(d^2),\qquad
 \tau(Z^2)=s_0^2+O(d^2). \tag{13}
$$
还需同阶的混合矩。用 (7)(8)(12)，
$$
 \tau(V^2)=\operatorname{tr} E\rho E^*U
 =r\tau(U^2)+\tau(W E^* U)
 =r\tau(U^2)+O(d^2),
$$
因为 $E^*U=s_0 E^*+O_\rho(d)$。所以
$\tau(Z T_1)=g s_0^2+O(d^2)$：将 $\tau(U^2+V^2)=s_0^2+O(d^2)$ 与上式联立，交叉项用 (10)。再用 (8) 得
$$
 \tau(H T_1)=s_0 m+\beta\tau(Z(T_1-s_0 I))+\tau(Y(T_1-s_0 I))
            =s_0 m+O(d^2). \tag{14}
$$
相反方向同样先移项再消去线性误差：
$$
 \begin{aligned}
 \tau(HV)&=\operatorname{tr}E\rho H E^*
   = r\tau(E H E^*)+\tau(W H E^*)\\
 &=-r\tau(HU)+O(d^2).
 \end{aligned} \tag{15}
$$
这里首项用 (10)，末项由 $HE^*=-c E^*+O_\rho(d)$ 及 (8) 控制。联立 (14)(15)，因 $1-r$ 和 $g$ 一致离零，得
$$
 \tau(HZ)=s_0 m/g+O(d^2)=c s_0+O(d^2).
$$
最后代回 $N$，由 (13) 得
$$
 \begin{aligned}
 N&=c^2-\delta-2\beta\operatorname{Re}\tau(HZ)+\beta^2\tau(Z^2)\\
  &=-\delta+O(c\,d^2).
 \end{aligned}
$$
即 $N+\delta\le C c(N+\delta)$。由 (5) 左侧严格正，故 $c$ 一致离零，证明 (1)。

**剩余边界。** 证明没有对角化不同块，也没有将几乎相等的谱值粗暴合并成重谱。$L\to0$ 时带分离会退化，$L\to\infty$ 时局部相似变换的界会退化，均不由本论证自动覆盖。对于真正不等行长、谱比非退化但 (1) 不矛盾的极值，仍须另外排除。
