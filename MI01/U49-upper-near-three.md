# U49：接近 3 的上界指数区间

**定理。** 存在绝对常数 $\varepsilon>0$，使得对 $3-\varepsilon<p<3$，任意有限两块行、任意有限列数、相容复矩形块构成的 $T$ 都满足
$$
 \boxed{\qquad\|T\|_p\le\|C_p(T)\|_p,\qquad C_p(T)_{ij}=\|T_{ij}\|_p.\qquad}
$$
同一结论由连续性延及 $p=3$。常数不依赖尺寸；本证明不给 $\varepsilon$ 的有效数值。这里仅处理高指数上界，不能无条件反向对偶到所有低指数输入，未解决 MI-01 的全部开区间。经典证明，非 Lean。

**主要依赖。** [G04](G04-global-extremal-pencils.md) 的紧化与支撑；[U07](U07-two-column-curvature.md) 的失配参数；[R03a](R03a-uniform-mismatch.md) 的三射线排除及两列失配下界；[R03b](R03b-compact-scalar-interior.md) 的两列紧化；[U48](U48-cubic-scaling.md) 的伸缩下界；[L08](L08-triangular-stability.md) §1 的三角表比较。这些文稿及其注明的依赖构成本证明的前提。三角测试沿用 [Ma 的 2026-12-05 预印本](https://doi.org/10.5281/zenodo.24859135) §§7–9 的思路；这里用的是本仓库可逐步检查的三槽上界，不依赖其标量区间程序。核心是把 **U07 高失配** 转成一个匹配尺度的**严格下界**，与 U48 的整条伸缩估计相配。

## 1. 只在标量表上取极限

若结论不成立，可取 $p\uparrow3$ 的一列严格反例。对每一项，在其固定的两行输出尺寸上、任意输入宽度与列数中取归一化严格全局极大值 $\gamma>1$。以 [G04](G04-global-extremal-pencils.md) 的线性依赖消列，选取至多三列且标量外积线性无关的实现。一列由 Schatten $p/2$ 三角不等式立即排除；三列由 R03a 排除。故充分靠后均为两列。记
$$
 V=C_p(T),\quad S=VV^T,\quad Q=TT^*,\quad
 s=p/2,\quad q=s/(s-1),\quad
 \operatorname{tr}S^s=1,\quad\gamma=\|Q\|_s .
$$
可交换列使 $\det V>0$。R03b 表明可沿子列令 $V$ 趋于逐项严格正、行列式严格正的二阶实矩阵：归一化 $\|V\|_p=1$ 与归一化最大槽为一的比例一致有界且离零。因此 $\lambda_{\min}(S),S_{12}$ 一致离零。无需在变化的矩阵维数上取极限。

令
$$
 H=S^{s-1}=\begin{pmatrix}h&g\\g&l\end{pmatrix},\qquad
 Z=\gamma^{-1}(Q/\gamma)^{s-1},\qquad
 w_i=V_{1i}V_{2i},\quad w=w_1+w_2 .
$$
设 $P=\operatorname{diag}(1,0)$，用 $g_{\rm mis}$ 区分 U07 的 $g$ 和此处的 $H_{12}$：
$$
 g_{\rm mis}=\det(V)\left(V^{-1}\left.\frac{d}{du}(H+uP)^q\right|_{u=0} V^{-T}\right)_{12}.
$$
同时反转两行与两列保留行列式，使 $g_{\rm mis}$ 变号，因为导数中的 $P$ 变成 $I-P$ 而 $qH^{q-1}=qS$ 在合同后为标量矩阵。故可假定 $g_{\rm mis}\ge0$，必要时再取子列。由 R03a (1)，极限满足 $g_{\rm mis}\ge w$。

## 2. 失配强迫一个大角度

**本节暂以相同字母表示极限标量**，于是 $q=3,\ H=(VV^T)^{1/2}$，且 $h,l,g>0,\ e=hl-g^2>0$。写
$$
 V=H O,\qquad O=\begin{pmatrix}a&b\\-b&a\end{pmatrix},\qquad a^2+b^2=1.
$$
因 $V_{11}+V_{22}=a(h+l)>0$，有 $a>0$。使用 $(H+uP)^3$ 的一次项，
$$
 \begin{aligned}
 g_{\rm mis}
 &=e\big[O^T(H^{-1}PH+P+HPH^{-1})O\big]_{12}\\
 &= w_2-w_1+eab .
 \end{aligned}
$$
确实，除 $P$ 项外的两项给 $2ab(hl+g^2)+(a^2-b^2)(l-h)g=w_2-w_1$。所以 $eab\ge2w_1>0$，特别地 $b>0$。令
$$
 R=V_{11}/V_{21},\qquad \rho=g^2/(hl)\in(0,1),\qquad j=Rg/h .
$$
由 $Rg-h=be/V_{21}$、$Rl-g=ae/V_{21}$，
$$
 j>1,\qquad (Rg-h)(Rl-g)\ge2eR,\qquad
 (j-1)(j-\rho)\ge2(1-\rho)j .
$$
因此 $y=j-1>0$ 满足 $y^2-(1-\rho)y-2(1-\rho)\ge0$。此二次式在 $y=2(1-\rho)$ 处为 $-2\rho(1-\rho)<0$，故
$$
 \boxed{\quad j>1+2(1-\rho).\quad}                                 \tag{1}
$$

## 3. 匹配第一列的伸缩

恢复序列；以星号表示第 2 节的极限。记 $D_x=\operatorname{diag}(\sqrt x,1)$（在块空间上张量相应恒等算子），$H_x=D_x H D_x,\ Z_x=D_x Z D_x$。取正对角的下三角 Cholesky 分解
$$
 L=\begin{pmatrix}\alpha&0\\\beta&\tau\end{pmatrix},\qquad LL^T=H_x^{q-1}.
$$
因为 $g>0$，由正幂的正差商，$\beta>0$。要选 $x>1$ 使
$$
 \sqrt{x}\,\alpha/\beta= V_{11}/V_{21}.                            \tag{2}
$$
在极限 $q=3$ 时
$$
 \alpha^2=x(xh_*^2+g_*^2),\qquad
 \alpha\beta=\sqrt{x}g_*(xh_*+l_*).
$$
所以 (2) 等价于
$$
 j_*=\frac{x(xh_*+\rho_*l_*)}{xh_*+l_*}.
$$
右式在 $x>0$ 上严格增，从零趋无穷，且严格小于 $x$。故有唯一极限根 $x_*>j_*>1$。在 $x_*$ 两侧各取一个固定点，使左端点大于一。按连续性，充分靠后的每一项都可在两点间选取 (2) 的根，且任意这样的选择均趋于 $x_*$。这保证了 U48 所需的固定伸缩紧区间。

极限三角因子满足
$$
 \theta_*:=\frac{\tau_*^2}{l_*^2}
   =\frac{x_* h_*^2(1-\rho_*)^2}{x_*h_*^2+g_*^2}
   < (1-\rho_*)^2 <\min\{1,(x_*-1)^2\},                          \tag{3}
$$
其中 $\tau_*^2=\det(H_{x_*})^2/\alpha_*^2$，最后用到 (1)。

## 4. 只用普通三角形上界的接触测试

以下都在序列的各有限项上取 (2) 的根。沿用 U48 的记号，$D_2=l^q-\operatorname{tr} Z_{22}^q\ge0$，$F(x)=\operatorname{tr} H_x^q-\operatorname{tr} Z_x^q$。我们证明
$$
 F(x)\le \tau^2 l^{\,1-q} D_2.                                     \tag{4}
$$

第一列写作 $(V_{11}U;V_{21}W)$，$\|U\|_p=\|W\|_p=1$。G04 给出 $\operatorname{tr}Z Q_1=v_1^T H v_1$，其中 $Q_1$ 是该列 Gram，$v_1$ 是标量第一列。令
$$
 N=(Z_{22}/l)^{(q-1)/2},\qquad r=\|N\|_p^p=1-D_2/l^q\in[0,1],\qquad
 \mathcal L=\begin{pmatrix}\alpha U&0\\\beta W&\tau N\end{pmatrix}.
$$
由 (2)，$\mathcal L$ 第一列经 $D_x$ 左乘后恰为原第一列的正比例；第二列单独算迹。因此
$$
 \operatorname{tr} Z_x\mathcal L\mathcal L^*
 =\operatorname{tr}H_x LL^T-l\tau^2(1-r)
 =\operatorname{tr} H_x^q-l\tau^2(1-r)=:B_x .                      \tag{5}
$$

此时只需普通三角表的上界。对 $\mathcal L^*$ 用 L08 §1 (4)–(5) 即得
$$
 \|\mathcal L\|_p^p\le
 \left\|\begin{pmatrix}\alpha&0\\\beta&\tau r^{1/p}\end{pmatrix}\right\|_p^p
 =:f(r).
$$
为明确范围：三正槽经补零、块行列酉变换能各自化正，按交叉槽归一；L08 (4) 的两个积分系数对所有正的对角比都非负，归一化形状的两个混合迹由 Hölder 至多为一，不需对角比小于一。零槽再用连续性。这里没有使用待证的四槽比较。

设 $M=(\alpha,\beta)^T(\alpha,\beta)$，$P_2=\operatorname{diag}(0,1)$。则 $f(r)=\operatorname{tr}(M+\tau^2 r^{1/s}P_2)^s$，且在 $r>0$ 时
$$
 f'(r)=\tau^2\big[(r^{-1/s}M+\tau^2 P_2)^{s-1}\big]_{22}.
$$
由 $0<s-1<1$ 和 Löwner–Heinz，导数非增，故由 $r=1$ 处的凹切线及 $(q-1)(s-1)=1$，
$$
 f(r)\le f(1)+l\tau^2(r-1)=B_x .
$$
因 $B_x\ge\|\mathcal L\|_p^p>0$，(5) 及 Schatten Hölder 给
$$
 B_x\le (\operatorname{tr} Z_x^q)^{1/q}\|\mathcal L\|_p^2
       \le(\operatorname{tr} Z_x^q)^{1/q}B_x^{1/s}.
$$
所以 $\operatorname{tr} Z_x^q\ge B_x$，即得 (4)。

## 5. 两个方向的严格冲突

用 U48 的 $\Delta=\mathcal C(A)-\mathcal C(B)>0,\ m=\gamma^{-q},\ \zeta=1-m$，记
$$
 C_0=3m\Delta+\zeta(h^3+l^3).
$$
有 $C_0\gtrsim\Delta$，因 $\gamma\le2$。U48 (1)、(10) 及 $D_i\ge0$ 给出
$$
 D_2\le C_0+o(\Delta),\qquad
 F(x)\ge\min\{1,(x-1)^2\}\,C_0+o(\Delta).
$$
再由 (4)，除以 $C_0$ 取极限即得
$\min\{1,(x_*-1)^2\}\le\theta_*$，与 (3) 矛盾。

这排除了任何趋于 $3$ 的上界严格反例序列，因此得到所述统一指数邻域。逻辑上没有要求固定某一维数后再选择指数邻域，也没有以 $p=3$ 的等号分类或计算扫描代替严格冲突。
