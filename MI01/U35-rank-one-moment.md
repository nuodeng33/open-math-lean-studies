# U35：二阶输出的九个谱矩只差一个定号秩一项

**范围。** [U34](U34-real-extremizer.md) 的 $2<p<3$ 上界全局极大值，两个真实输出支持各为二，列数任意，$\gamma>1$。以下把所有列的形状数据与总谱的四点差商直接联系起来，允许纯轴列、总谱重合及总 Gram 有核。只推导必要条件，非三列排除，经典证明，未 Lean。

## 1. 形状矩阵和四点差商

沿用 U34 的实规范，$\Theta=Q^{1/\kappa}/\gamma^s=(X,K;K^T,Y)$，$M=\gamma^{-(\kappa+1)}$，$D=\det K>0$。记
$$
 v(a,\tau)=(a^2-\tau^2,-a,1)^T,\qquad
 \mathcal L f=[\theta_1,\theta_2,\theta_3,\theta_4]_z\,M^{-1}z^\kappa f(z),
$$
$\theta_i$ 是 $\Theta$ 的四个谱点，重合处用 Hermite 差商。零点若存在则单重，由 G06 §1，或仅由 $X,Y\succ0$ 得重数至多二亦够。

混合列取
$v_{ij}=v(\ell_{ij},\tau_{ij})$ 和 U34 (2) 的 $h_j>0$。纯上列 $(U;0)$ 的非零格仍按 U34 §2 定义（$g_1=(S^{s-1})_{11}$），取 $\det U>0$，
$$
 v_{1j}=v(\ell_{1j},\tau_{1j}),\quad v_{2j}=(1,0,0)^T,\qquad
 h_j=\det U/\tau_{1j} .
$$
纯下列对称。定义
$$
 G=\sum_j h_j v_{1j}v_{2j}^T-\mathcal L\big(v(z,0)v(z,0)^T\big),
 \qquad b_0=\sum_{\text{混合 }j}h_j\tau_{1j}\tau_{2j}>0 .
 \tag{1}
$$
对 $w\in\mathbb R^3$ 写 $\delta(w)=w_2^2-w_1 w_3$。以下将证：

- $X,Y$ 各有两个不同特征值。取实正交行基使 $X=\operatorname{diag}(x_1,x_2),\ Y=\operatorname{diag}(y_1,y_2)$，$x=x_1-x_2>0,\ y=y_1-y_2>0$，保持 $D>0$。记
$$
 K=\begin{pmatrix}a&b\\ c&d\end{pmatrix},\quad
 u=ab+cd,\quad v=ac+bd,\quad N=Duv-abcd\,xy .
$$
- **必有 $N>0$**，而且
$$
 \boxed{\quad G=\frac{b_0}{N}\,U V^T,\qquad
 \delta(U)=\frac{x}{y}N,\quad \delta(V)=\frac{y}{x}N\quad} \tag{2}
$$
其中
$$
 U=\begin{pmatrix}
 x_1^2cd+x_2^2ab-Dxv/y\\
 -x_1cd-x_2ab\\u
 \end{pmatrix},\quad
 V=\begin{pmatrix}
 y_1^2bd+y_2^2ac-Dyu/x\\
 -y_1bd-y_2ac\\v
 \end{pmatrix}.
$$
特别地 $G$ 恰秩一。不除以 $u,v$，它们之一甚至二者都可以为零。$K$ 至多有一格零，若有则必在**非对角**位置。

## 2. 消失至一阶的残差

暂在可变 Hermitian 矩阵 $\Xi=(X',K';K'^*,Y')$ 上计算，置
$$
 P(X')=(1,\operatorname{tr}X',\det X')^T,\qquad
 D'=|\det K'|.
$$
定义混合列的测试函数（该列的 $\ell_i,\tau_i$ 暂固定）
$$
 F_j(\Xi)=
 (\det A'-\tau_1^2)(\det B'-\tau_2^2)+(D')^2
 -\operatorname{tr}((A')^\sharp K' (B')^\sharp (K')^*)-2D'\tau_1\tau_2 ,
 \tag{3}
$$
其中 $A'=\ell_1I-X', B'=\ell_2 I-Y'$。纯上列用 $F_j(\Xi)=\det A'-\tau_1^2$；纯下列对称。定义
$$
 \mathscr R(\Xi)=\sum_j h_j F_j(\Xi)-\mathcal L\det(zI-\Xi).
$$
则
$$
 \mathscr R(\Theta)=0,\qquad d\mathscr R|_\Theta=0 . \tag{4}
$$

证明：混合列由 U34 (3) 取零，按 (3) 直接微分得 $-h_j\,dF_j|_\Theta[E]=\operatorname{tr}Q_j E$，各块正是 U34 (2)。例如 $X'$ 的负梯度为 $(\det B-\tau_2^2)A^\sharp-(KB^\sharp K^*)^\sharp$，交叉块的负梯度（按整阵迹配对）为 $A^\sharp K B^\sharp+(\tau_1\tau_2-D)K^\sharp$。在纯上列由非零格 Euler 方程有 $AU=\tau_1 U^\sharp$，故 $\det A=\tau_1^2,\ UU^*=h_j A^\sharp$，得到同样结论。

令 $\chi(z)=\det(zI-\Theta)$。$\mathcal L\chi=0$，而 $\mathcal L\operatorname{adj}(zI-\Theta)=Q$：在任一谱向量上是 $\mathcal L(\chi(z)/(z-\theta_i))=M^{-1}\theta_i^\kappa$。这是直接的差商消节点公式，含重根。微分行列式后即得 (4)。

现在分别对角化 $X,Y$，不先要求两谱简单。记
$$
 P=P(X),\quad P_i=(0,1,x_{3-i})^T,\qquad
 R=P(Y),\quad R_j=(0,1,y_{3-j})^T,
 \quad C_{ij}=P_i^T G R_j,\quad c_0=G_{33},\quad W=b_0-Dc_0 .
$$
由二阶行列式 Schur 展开，在 $X',Y'$ 保持对角时，
$$
 \mathscr R=P(X')^TG P(Y')-\sum_{i,j}|K'_{ij}|^2 C'_{ij}
        +c_0 (D')^2-2b_0 D' . \tag{5}
$$
$C'_{ij}$ 是用 $X',Y'$ 对角元代入的同一公式。理由是 $P^Tv(\ell,\tau)=\det(\ell I-X)-\tau^2,\ P_i^Tv(\ell,\tau)=x_{3-i}-\ell$，总谱项相当于 $\ell_1=\ell_2=z,\tau_1=\tau_2=0$。由 (4) 对实 $K$ 各格求导得
$$
 C_{ij}K_{ij}+W K^\sharp_{ij}=0. \tag{6}
$$
所以 $\sum K_{ij}^2 C_{ij}=-2WD$，再由 (5) 和对角导数得
$$
 \begin{aligned}
 P^T G R &= c_0D^2,\\
 P_i^T G R &=\sum_j K_{3-i,j}^2 e_3^T G R_j,\qquad
 P^T G R_j=\sum_i K_{i,3-j}^2 P_i^T G e_3 .
 \end{aligned} \tag{7}
$$
这里 $e_3=(0,0,1)^T$。

## 3. 标量谱及配对边界

若 $X$ 标量，$K^T K$ 与 $Y$ 交换时，可先同基对角化这两阵，再由第一行自由正交基使 $K$ 对角。此时 $\Theta$ 是配对直和，由 G04 §4 的 Ma 配对支撑比较，不可能严格违例。这也涵盖 $Y$ 同时标量的情形。

否则 $Y$ 谱简单，$K$ 两列 $k_1,k_2$ 线性无关且不正交。因 $C_{1j}=C_{2j}$，(6) 中每列的 $K^\sharp$ 垂直于 $K$ 另一列，不可能与本列平行，故 $W=0,\ C_{ij}=0$。于是 $c_0=b_0/D>0$。对 $X$ 取任意实对称无迹扰动 $E$；因 $X$ 标量，$P(X)$ 导数为零。由 (3) 及总谱项，(4) 要求
$$
 \sum_{j=1}^2(e_3^T G R_j)\, k_j k_j^T
$$
为标量阵（$\operatorname{adj}(\ell I-X)$ 的该方向导数为 $E$）。两列不正交且独立，只有两系数皆零可行：以 $K^{-1}$ 作合同，非零标量阵将产生非对角的 $(K^TK)^{-1}$。但两系数之差为 $\pm c_0 y\ne0$。故 $X$ 非标量，同理 $Y$ 非标量。若 $K$ 两格为零，由可逆性直接配对，亦排除。

## 4. 一格纯虚扰动的二阶符号

对任一矩阵格 $(i,j)$，保持 $X,Y$ 不动，令 $K_\epsilon=K+\mathrm i\epsilon E_{ij}$，相应的 Hermitian 总阵记为 $\Theta_\epsilon$。我们证明
$$
 C_{ij}+\frac WD (K^\sharp_{ij})^2\le0 . \tag{8}
$$
不能只用 (4) 得二阶符号，因为 $\mathscr R$ 并非原目标。以下分别构造列和控制总谱。

**列的实现。** 有保持原压缩表的列 Gram $Q_{j,\epsilon}$，使
$$
 \operatorname{tr}\Theta_\epsilon Q_{j,\epsilon}
 =\operatorname{tr}\Theta Q_j -h_j F_j(\Theta_\epsilon)+O(\epsilon^4). \tag{9}
$$
此处 $j$ 改指块列。纯列不变即可。对于混合列，先以行标量相位使 $\det K_\epsilon=D_\epsilon>0$；可在零附近光滑选取，且 $-\epsilon$ 对应共轭，零点不改基。该操作保持 (3) 和总谱，最后把构造的列同样换回即可。

固定这列的 $\tau_1,\ell_2,\tau_2$，暂把 $\ell_1$ 改成 $\ell_1+\eta$，令改后的 (3) 在 $\Theta_\epsilon$ 上取零。在原点对 $\ell_1$ 的偏导数为
$$
 \operatorname{tr} H_1=\|U_j\|_F^2/h_j>0,
$$
其中 $H_1$ 如 U34 §2，$U_j$ 是这列的实际上块，$\|\cdot\|_F$ 是 Frobenius 范数。故可解出光滑偶函数
$$
 \eta=-h_j F_j(\Theta_\epsilon)/\|U_j\|_F^2+O(\epsilon^4)=O(\epsilon^2).
$$
以改后的数据计算 $H'_1$。它仍正定，且由改后 (3) 反推
$\det H'_1=(\tau_1 R_2+\tau_2 D_\epsilon)^2$，$R_2=\det B-\tau_2^2>0$ 不变。取
$$
 \widetilde U=(h_j(H'_1)^\sharp)^{1/2},\qquad
 \widetilde V=R_2^{-1}\big[B^\sharp K_\epsilon^*\widetilde U+
                      \tau_2(K_\epsilon^*)^\sharp \widetilde U^\sharp\big].
$$
这两块满足改后 U34 (1)：第二式由 $R_2>0$ 的显式消元反推；第一式由
$H'_1\widetilde U=(\tau_1 R_2+\tau_2 D_\epsilon)\widetilde U^\sharp$ 反推。零点是原列（取上块正定的列规范）。$\det\widetilde U>0$，且 $\det\widetilde V$ 为实数：把两条方程分别与本块作复迹配对并相加，左侧实，右侧为 $2\tau_1\overline{\det\widetilde U}+2\tau_2\overline{\det\widetilde V}$。故附近均为正。各块的 Frobenius 范数平方和行列式都是光滑偶函数，距原值 $O(\epsilon^2)$。

将两块各自乘 $1+O(\epsilon^2)$ 的正数恢复原 Schatten $p$ 范数，记结果为 $U',V'$。在这一步，二次型
$$
 (\ell_1+\eta)\|U'\|_F^2+\ell_2\|V'\|_F^2
 -2\tau_1\operatorname{Re}\det U'-2\tau_2\operatorname{Re}\det V'
 -\operatorname{tr}\Theta_\epsilon \binom{U'}{V'}\binom{U'}{V'}^*
$$
变成 $O(\epsilon^4)$：在 $\widetilde U,\widetilde V$ 它和其一阶导数皆为零，正是改后 U34 (1)。

另一方面，行列式正实的块 $B_*$ 的 $\|B_*\|_p^2$ 是 $\xi=\|B_*\|_F^2,\ \zeta=\det B_*$ 的光滑函数；将 $(\xi\pm\sqrt{\xi^2-4\zeta^2})/2$ 的 $s$ 次幂求和再取 $1/s$ 次幂，重根附近奇次根式项抵消。按 U34 单格公式，$g_i\|B_*\|_p^2$ 在原格关于 $(\xi,\zeta)$ 的梯度正是 $(\ell_i,-2\tau_i)$（先算不同奇异值再连续延拓）。所以对恢复后的 $B_*=U',V'$，
$$
 \ell_i\|B_*\|_F^2-2\tau_i\det B_*
 =g_i\|B_*\|_p^2+O(\epsilon^4).
$$
这也可用于原格等奇异值而扰动后分裂的情形。代回二次型，额外项为
$\eta\|U'\|_F^2=-h_j F_j(\Theta_\epsilon)+O(\epsilon^4)$，得到 (9)。

**总谱的控制。** 取 $t=\kappa+1$，
$\phi(z)=|z|^t/(Mt)$。有
$$
 \operatorname{tr}\phi(\Theta_\epsilon)-\operatorname{tr}\phi(\Theta)
 =-\mathcal L\det(zI-\Theta_\epsilon)+o(\epsilon^2). \tag{10}
$$
理由如下：$\chi_\epsilon(z)=\det(zI-\Theta_\epsilon)$ 为 $\epsilon$ 的偶函数，$\chi_\epsilon-\chi=O(\epsilon^2)$ 逐系数成立。用多项式 $P_0$ 在每个总谱点匹配 $\phi$ 的值及一、二阶导数，并至少匹配到各自重数阶。正谱点光滑，零点因 $t>3$ 和重数界也允许。按 Weyl 估计谱点变动 $O(|\epsilon|)$，故左式以 $P_0$ 替代只差 $o(\epsilon^2)$。形式 Laurent 展开
$$
 \log(\chi_\epsilon/\chi)
 =-\sum_{k\ge1}\operatorname{tr}(\Theta_\epsilon^k-\Theta^k)/(kz^k)
 =(\chi_\epsilon-\chi)/\chi+O(\epsilon^4)
$$
对任意固定阶系数适用。乘 $P'_0(z)$ 取 $z^{-1}$ 系数，得多项式迹差等于
$-[\theta_1,\ldots,\theta_4]_z P'_0(z)(\chi_\epsilon(z)-\chi(z))+O(\epsilon^4)$；
此差商恒等式对多项式除以 $\chi$ 取余即得。匹配导数和 $\mathcal L\chi=0$ 给 (10)。

**合并。** 由全局最大性，保持压缩表的上述 $Q_\epsilon=\sum Q_{j,\epsilon}$ 满足
$$
 \operatorname{tr}\Theta_\epsilon Q_\epsilon\le
 \gamma\|\Theta_\epsilon\|_t\le 1/s+\operatorname{tr}\phi(\Theta_\epsilon).
$$
零点两次等号。这里允许 $\Theta_\epsilon$ 不是 PSD，故未偷用总谱严格正的假设。由 (9)(10) 得 $\mathscr R(\Theta_\epsilon)\ge-o(\epsilon^2)$。
而 $D_\epsilon^2=D^2+\epsilon^2(K^\sharp_{ij})^2$，(5) 的二阶系数就是 $-C_{ij}-(W/D)(K^\sharp_{ij})^2$，得到 (8)。

## 5. 秩一恢复

用 $x,y>0$ 时的两组基 $(P,P_1,P_2)$、$(R,R_1,R_2)$。由
$e_3=(P_2-P_1)/x=(R_2-R_1)/y$，给定四格 $C$ 后，(7) 已唯一确定 $G$。若 $abcd\ne0$，(6) 给
$$
 (C_{ij})= -W\begin{pmatrix}d/a&-c/b\\-b/c&a/d\end{pmatrix},
 \qquad (C_{ij})=
 Hxy\begin{pmatrix}
 bc d^2&-a c^2 d\\ -a b^2 d&a^2 bc
 \end{pmatrix},\qquad H=-\frac W{abcd\,xy}. \tag{11}
$$
$W$ 非零，否则 $C=0$ 进而 $G=0$，与 $b_0>0$ 矛盾。(8) 应用于第一格给
$W bcd/(aD)\le0$，即 $H>0$。

若恰有一格缺失，(6) 在该格迫 $W=0$，其余三格 $C$ 全零，缺失格的 $C$ 由 (8) 非正。又 $c_0=b_0/D>0$，且
$c_0=(C_{11}+C_{22}-C_{12}-C_{21})/(xy)$，故必缺非对角格，且该格 $C$ 严格负。此时 (11) 的第二式仍成立，取 $H=c_0/(uv)>0$：例如 $b=0$ 时 $uv=ac^2d>0$，$c=0$ 时 $uv=ab^2d>0$。

最后核实 (11) 第二式和 (7) 恰由 $G=HUV^T$ 满足。直接计算
$$
 (P_1^TU,P_2^TU)=x(-cd,ab),\quad
 (R_1^TV,R_2^TV)=y(-bd,ac),\quad
 P^TU=-Dxv/y,\quad R^TV=-Dyu/x .
$$
例如 $\sum_j K_{2j}^2 R_j^T V=y(-bdc^2+acd^2)=ycdD$，与 (7) 中 $i=1$ 的式子一致，其余按相同代入即得。故 $c_0=Huv$，
$W=-Habcd\,xy$，于是 $b_0=HN$。由 $b_0,H>0$ 得 $N>0$，展开 $\delta(U),\delta(V)$ 即得 (2)。

**用途与边界。** (1) 的总谱项是一个 Hankel 型差商矩阵，不得当成正权分布。现在所有二阶子式、两个二次锥符号以及
$\delta(U)\delta(V)=N^2$ 需同时兑现。尚无证明三条实际列不能兑现这些条件。
