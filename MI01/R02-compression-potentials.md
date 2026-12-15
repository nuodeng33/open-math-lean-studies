# R02：两侧行压缩的互补切势；接近 3 时排除非退化谱窗

**结论。** 有绝对常数 $\varepsilon>0$，使得当 $3-\varepsilon<p<3$ 时，[U43](U43-mass-curvature.md) 的三条独立标量射线严格全局极大值及其包含的 [U07](U07-two-column-curvature.md) 两列 $g=0$ 的严格全局极大值，必满足
$$
 \boxed{\qquad \lambda_{\min}(S)/\lambda_{\max}(S)<9/100.\qquad} \tag{1}
$$
这里 $S=C_p(T)C_p(T)^T$，不限制输出维数、列数或两行长短比。不对未满足 U43 双曲率假设的极值作结论；也不把排除极值误读成给定谱窗内每个输入的不等式。$\varepsilon$ 是存在性阈值，未给数值。经典推导，未 Lean。

方法与 [R01](R01-modular-reflection.md) 不同：在较短行上同时表达两侧压缩迹，针对目标标量表选择其中一侧。接近 $p=3$ 时两个曲率的某一组合在固定一次矩的扰动上具有正定性；其余只需控制一维概率分布。端点两条切势各有一组显式正因式，且两种乘子的符号互补。

## 1. 谱核与两侧压缩

置 $s=p/2=1+\alpha,\ q=1+1/\alpha$。记 $X=Q/\gamma=A^{1/\alpha}$，其中 $Q=TT^*$；比较端为 $S=B^{1/\alpha}$。均按 U43 归一化，$P$ 为**较短行**的投影，等长任选。均有相同的 $M=\operatorname{tr}P X^s$（右侧相应换成 $S$），且
$$
 \begin{aligned}
 \mathcal D_s(X)&\ge\mathcal D_s(S),&
 \mathcal D_q(X^\alpha)&\le\mathcal D_q(S^\alpha),\\
 U_-(X)&<U_-(S),& U_+(X)&<U_+(S),\\
 U_-(X)&=\operatorname{tr}(PXP)^s,&
 U_+(X)&=\operatorname{tr}((I-P)X(I-P))^s-\operatorname{tr}X^s+sM.
 \end{aligned} \tag{2}
$$
第一行及质量见 [U04](U04-three-column-curvature.md) 或 U07，换行不改变曲率。压缩的严格性直接来自 $\|Q_{ii}\|_s\le S_{ii}$（逐列三角不等式）、$\gamma>1$、两个 $S_{ii}>0$ 和总迹相等。$S$ 正定且有非零交叉，故有两个不同正谱值。

以连续差商定义
$$
 H_G(x,y)=xy\frac{x^\alpha-y^\alpha}{x-y},\qquad
 H_F(x,y)=(xy)^\alpha\frac{x-y}{x^\alpha-y^\alpha},\qquad
 K=H_G-\lambda H_F .
$$
有一端为零时两核均为零。若 $x_i$ 为 $X$ 谱值、$P_{ij}$ 在相应谱基中，按 U04 展开 $L_s,L_q$，用 $P^2=P$，有
$$
 \mathcal T(X):=\sum_{ij}|P_{ij}|^2 K(x_i,x_j)
 =(\alpha-\lambda/\alpha)M-\mathcal D_s(X)+\lambda\mathcal D_q(X^\alpha). \tag{3}
$$
故对 $\lambda,\mu\ge0$、任意实 $\delta$ 及任一符号，有
$$
 \mathcal T(X)+\delta M+\mu U_\pm(X)\le
 \mathcal T(S)+\delta M+\mu U_\pm(S),
 \tag{4}
$$
$\mu>0$ 时严格。

## 2. 固定一次矩上的条件正定性

对每一固定 $L<\infty$，当 $\alpha$ 从下方充分接近 $1/2$ 时，任意 $0\le\lambda\le L$ 皆有
$$
 \sum_{ij}\bar v_i v_j K(x_i,x_j)\ge0
 \quad\text{若}\quad \sum_i v_i x_i=0 . \tag{5}
$$
可略去零谱。减去 $xy^\alpha+yx^\alpha$ 不改变 $H_F$ 在此子空间的二次型。令 $l=\tfrac12\log(x/y)$，则
$$
 \frac{H_G(x,y)}{(xy)^{s/2}}=\frac{\sinh(\alpha l)}{\sinh l},\qquad
 \frac{H_F(x,y)-xy^\alpha-yx^\alpha}{(xy)^{s/2}}
 =\frac{\sinh((1-2\alpha)l)}{\sinh(\alpha l)}.
$$
对 $0<b<d$，
$$
 \int_{\mathbb R} e^{-i\omega l}\frac{\sinh(bl)}{\sinh(dl)}\,dl
 =\frac{\pi}{d}\frac{\sin(\pi b/d)}{\cosh(\pi\omega/d)+\cos(\pi b/d)}.
$$
例如换元 $u=e^{2dl}$，将两个幂次的差分开，使用
$\operatorname{pv}\int_0^\infty u^{z-1}/(1-u)\,du=\pi\cot(\pi z)$
（$0<\operatorname{Re}z<1$，在 $1$ 分开、后一段取倒数，按几何级数求和即得余切部分分式）。
因此第二个核的 Fourier 密度至多是第一个的 $O(1-2\alpha)$ 倍，常数对频率一致，因 $\cosh(\pi\omega/\alpha)\ge\cosh(\pi\omega)$。由 Fourier 反演，减去 $\lambda$ 倍第二核后得到非负二次型，再乘回 $(xy)^{s/2}$ 即 (5)。

## 3. 化为单行概率分布

给定有限支撑的非负实轴概率分布 $\nu$，记
$$
 m_1(\nu)=\int x\,d\nu,\quad m_s(\nu)=\int x^s\,d\nu,\quad
 k_\nu(u)=\int\frac{x}{x+u}\,d\nu(x),\qquad c_s=\frac{s\sin(\pi\alpha)}{\pi}.
$$
定义
$$
 V_-(\nu)=m_1(\nu)^s,\qquad
 V_+(\nu)=c_s\int_0^\infty u^{s-1}[-k_\nu(u)-\log(1-k_\nu(u))]\,du.
$$
在 $\operatorname{ran}P$ 取 $PXP$ 的单位正交谱基 $e_j$，记 $\nu_j$ 为 $X$ 对 $e_j$ 的谱分布。则
$$
 \mathcal T(X)\ge\sum_j\iint K(x,y)\,d\nu_j(x)d\nu_j(y),\qquad
 M=\sum_j m_s(\nu_j),\qquad U_\pm(X)\ge\sum_j V_\pm(\nu_j). \tag{6}
$$
第一式把 $P=\sum_j e_je_j^*$ 代入 (3) 左端：异向量项即 (5)，其一次矩为相应的 $\langle e_i,Xe_j\rangle=0$。$U_-$ 一式取等。为证 $U_+$，写 $L_u=P X(X+uI)^{-1}P$ 在 $\operatorname{ran}P$ 上的压缩。则
$$
 U_+(X)=c_s\int_0^\infty u^{s-1}
             \operatorname{tr}[-L_u-\log(I-L_u)]\,du. \tag{7}
$$
确实，由积分求导有 $x^s=c_s\int_0^\infty u^{s-1}[x/u-\log(1+x/u)]\,du$。对 $X^{1/2}(I-vP)X^{1/2}$ 的迹幂取 $v=1$ 相对 $v=0$ 的一阶余项；末端非零谱等于另一行压缩的非零谱，且行列式引理给 $\log\det$ 的改变量 $\log\det(I-vL_u)$。导数项为 $-sM$，即得 (7)。各余项无穷端为 $O(u^{-2})$、零端为 $O(1+|\log u|)$（不含外权），不要求 $X$ 非奇异。由标量凸性在 $e_j$ 基取对角即得 (6)。对标量二阶的 $S$，因 $P$ 秩一，(6) 全部取等。

记 $d=\lambda_{\min}(S)/\lambda_{\max}(S)=t^2$，反设 $3/10\le t<1$。把两端同除以 $\lambda_{\max}(S)$，各式仍同次成立。短行的标量分布为
$$
 \nu_0=w\delta_1+(1-w)\delta_{t^2},\qquad 0<w\le1/2 .
$$
我们要选择符号和 $\lambda>0,\ \mu\ge0,\ \delta\in\mathbb R$，使
$$
 \mathcal E(\nu)=\iint K(x,y)\,d\nu(x)d\nu(y)+\delta\,m_s(\nu)+\mu V_\pm(\nu)
 \ \ge\ 0,\qquad \mathcal E(\nu_0)=0, \tag{8}
$$
且等号迫 $\nu$ 是 $\nu_0$ 的同尺度伸缩（含全零）。第 6 节将用它收尾。

## 4. 两条标量切势

为此令
$$
 D=w+(1-w)t^2,\quad \Omega=w+(1-w)t,\quad
 \ell^2=1+t^2-D,\quad b=t^2/\ell^2,\quad C=D-b .
$$
对 $\nu_0$ 有 $k_{\nu_0}/(1-k_{\nu_0})=b/u+C/(u+\ell^2)$。定义
$$
 \begin{aligned}
 \Pi(x)&=2\int K(x,y)\,d\nu_0(y)+\delta x^s+\mu Z_\pm(x)-a,\\
 Z_-(x)&=sD^\alpha x,\qquad
 Z_+(x)=s\left(b x^\alpha+C x\frac{x^\alpha-\ell^{2\alpha}}{x-\ell^2}\right).
 \end{aligned} \tag{9}
$$
这里 $Z_\pm$ 是 $V_\pm$ 对概率权的一阶变分：对 $V_+$ 将上述 $k_{\nu_0}/(1-k_{\nu_0})$ 乘 $x/(x+u)$ 后积分，用
$\int_0^\infty u^\alpha/[(x+u)(y+u)]\,du=(\pi/\sin(\pi\alpha))(x^\alpha-y^\alpha)/(x-y)$。
两种 $V_\pm$ 都对概率权凸。若能使
$$
 \Pi(1)=\Pi(t^2)=\Pi'(1)=\Pi'(t^2)=0,\qquad
 \Pi(x)>0\quad(x\ge0,\ x\notin\{1,t^2\}), \tag{10}
$$
且参数满足 (5)，则 (8) 成立。事实上，按自变量整体伸缩 $\nu_0$，目标同次为 $s$；在尺度 $1$ 取导，(9) 给
$s\mathcal E(\nu_0)=\int x\Pi'(x)\,d\nu_0(x)=0$。
这里可直接对两个正节点求导，(7) 的标量积分及导数在尺度 $1$ 邻域可逐项求导。一般非零 $\nu$ 由同次性归一到 $m_1(\nu)=D$。此时 (5) 适用于差 $\nu-\nu_0$，展开二次式、用凸性及 (10) 得
$\mathcal E(\nu)-\mathcal E(\nu_0)\ge\int \Pi(x)\,d\nu(x)\ge0$。
取等则支撑只能在这两个节点上，一次矩已确定其权。

## 5. 两种 Hermite 系统及端点正因式

令 $x=y^2$。四个接触等式在 $t<1$ 时等价于 $\Pi(y^2)$ 在节点序列 $(t,t,1,1)$ 的前四个 Newton 系数为零，即取从零阶到三阶的前缀差商。用这一写法，系数矩阵在 $t=1$ 亦连续，表示 $1$ 为四重根。四个未知数是 $\lambda,\delta,\mu,a$。先把 $\alpha$ 置为 $1/2$，并在整个紧矩形 $3/10\le t\le1,\ 0\le w\le1/2$ 上讨论。

此时 $H_G(x,z)=xz/(\sqrt x+\sqrt z)$、$H_F(x,z)=x\sqrt z+z\sqrt x$。记
$$
 \delta_0=\frac{D}{2(1+t)^2},\qquad B_0=\frac{t\Omega}{2(1+t)^2},\qquad
 H=\frac{3(1-\ell)(\ell-t)}{2(1+\ell)(\ell+t)},\qquad H_-=0,\quad H_+=H.
$$
于是满足四个接触等式等价于如下有理恒等式：
$$
 \boxed{\quad
 \Pi(y^2)=(y-1)^2(y-t)^2\left[
  \frac{\delta_0 y+B_0}{(y+1)(y+t)}
       +\frac{\mu H_\pm}{y+\ell}
 \right].\quad} \tag{11}
$$
验证：第一项在 $-1,-t$ 的留数分别为 $2w,\,2(1-w)t^4$；另项在 $-\ell$ 的留数在正号分支为 $\tfrac32\mu C\ell^2$，因 $C\ell^2=(1-\ell^2)(\ell^2-t^2)$。与 (9) 一致，差为至多三次多项式；重合的极点按连续性合并。四个零条件即迫此多项式为零，反向显然。

比较 (11) 的无穷端三次项、二次项和零端一次项、常数项，即足以检验多项式差为零。得 $\delta=\delta_0+\mu H_\pm$，常数项唯一确定 $a$，另两式为
$$
 \begin{aligned}
 2\lambda D      &=3(1+t)B_0-t\delta_0+\mu p_\pm,\\
 2\lambda\Omega  &=3(1+t)\delta_0-B_0+\mu q_\pm,\\
 p_-&=0,\qquad q_-=\tfrac32\sqrt D,\\
 p_+&=\tfrac32 b+H\left(\frac{2t(1+t)}\ell+\frac{t^2}{\ell^2}\right)
    =\frac{3t(1+t)(1+t-\ell)}{(1+\ell)(\ell+t)},\qquad
 q_+=H(2(1+t)+\ell).
 \end{aligned} \tag{12}
$$
这里 $p_+>q_+$：写 $x=1-\ell$，有
$(1-\ell)(\ell-t)/(1+t-\ell)=x(1-t-x)/(t+x)\le(1-\sqrt t)^2$
（取极值或配方）。因此
$$
 \frac{q_+}{p_+}\le\frac{(1-\sqrt t)^2(3+2t)}{2t(1+t)}<1 ;
$$
右式随 $t$ 递减，在 $3/10$ 处用 $\sqrt{3/10}>27/50$ 即可。
由于 $\Omega\ge D>0$，(12) 中消去 $\lambda$ 后，$\mu$ 的系数 $p_\pm\Omega-q_\pm D$ 一正一负。故两个系统都可逆；只要取 $\mu\ge0$ 的解，第一式又保证 $\lambda>0$，因为 $3(1+t)\Omega>D$。此时 (11) 的方括号在 $y\ge0$ 处严格正。

回到 $\alpha<1/2$。在上述紧矩形上两组前缀差商系统均连续，故 $\alpha$ 充分接近 $1/2$ 时两者仍可逆，所有系数一致有界。两系统只有 $\mu$ 列不同，故 Cramer 公式的 $\mu$ 分子相同，分母异号：端点上分母异号可由 (12) 看出，也可在 $t=1$ 处直接看出（两种 $\mu$ 列对应 $\tfrac32 y^2,\tfrac32 y$，其和是 $\lambda$ 列的倍数），再用连续非零性。故总能选取 $\mu\ge0$ 的分支。

该分支对所有充分接近端点的 $\alpha$ 仍满足 $\lambda>0,\ \delta>0$ 及 (10)。严格地，若不然，取趋于 $1/2$ 的反例子列，在紧矩形内取收敛子列且固定符号。极限满足 (11) 且 $\mu\ge0$，$\lambda,\delta$ 严格正。若有额外非正点 $y$ 趋于无穷，则 (9) 中除 $\delta y^{2s}$ 外其余各项一致为 $O(1+y^2)$，不可能。有界的点若不趋两节点，取极限即与 (11) 矛盾；若趋于节点，则把 $\Pi(y^2)$ 除以 $(y-1)^2(y-t)^2$，此商正是函数 $v\mapsto\Pi(v^2)$ 在 $t,t,1,1,y$ 的四阶差商，因所有节点在正轴紧区间上，合流时仍连续。其极限为 (11) 中严格正的方括号，同样矛盾。最后，$\lambda$ 已一致有界，可再缩小端点邻域保证 (5)。故 (8) 得证。

## 6. 回到真正的两行极值

将 (8) 代入 (6) 得 (4) 左端非负，右端恰为零。所以 $\mu>0$ 已矛盾。若 $\mu=0$，也必须每个 $\nu_j$ 都是 $\nu_0$ 伸缩 $\xi_j\ge0$ 倍所得。由 $M$ 与标量端相同，$\sum_j \xi_j^s=1$。由 (6) 对负号恒取等，
$$
 U_-(X)=\sum_j(\xi_j D)^s=D^s=U_-(S),
$$
与 (2) 的严格压缩再度矛盾。这完成 (1) 的证明。

**未解决范围。** 当 $t\downarrow0$，上述正号分支的行列式控制会退化；当 $\alpha$ 远离 $1/2$，(5) 的 Fourier 支配也不再由此证明保证。此处没有把端点紧性外推到全部指数或全部标量谱比。
