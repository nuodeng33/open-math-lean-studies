# U42：二维输出三射线极值的 Lorentz 余维与负指数约束

**范围。** $2<p<3$，两行真实输出维数各为二。采用 [U34](U34-real-extremizer.md)、[U35](U35-rank-one-moment.md) 的**全局**严格上界违例极值，并已选到三个线性无关的标量列外积。若在该输出上限有反例，依 [G04](G04-global-extremal-pencils.md)、[U33](U33-two-column-small-support.md) 的结论（含其依赖）可作这种选择。本篇允许纯列、重谱和奇异总 Gram。只给必要条件，不宣称全体三列已排除。经典证明，未 Lean。

## 1. 检验式

沿用 $s=p/2,\ \kappa=1/(s-1),\ q=\kappa+1,\ B=S^{s-1},\ M=\gamma^{-q},\ \Theta=Q^{1/\kappa}/\gamma^s$。于是 $Q=M^{-1}\Theta^\kappa,\ \|S\|_s=1$。总谱为 $\theta_1,\ldots,\theta_4$。取 U35 的行基：
$$
 \Theta=\begin{pmatrix}X&K\\K^T&Y\end{pmatrix},\quad
 X=\operatorname{diag}(x_1,x_2),\quad Y=\operatorname{diag}(y_1,y_2),\quad
 K=\begin{pmatrix}a&b\\c&d\end{pmatrix}.
$$
$x=x_1-x_2,\ y=y_1-y_2,\ D=\det K,\ N=Duv-abcd\,xy$ 全严格正，其中 $u=ab+cd,\ v=ac+bd$。$K$ 至多缺一格，若缺格则为非对角格。记 $\mathcal E$ 为实对称扰动 $E$ 中两个行对角块也各自对角的八维空间（只少了行内换基）。

用 U35 §2 的残差多项式 $\mathscr R$（在实扰动邻域 $|\det K'|=\det K'$）。若在任一实总谱基中 $E$ 的四个对角元为 $e_i$，定义
$$
 \mathcal N(E)=d^2\mathscr R_\Theta[E,E]
       +\frac1M\sum_{i,k=1}^4 [\theta_i,\theta_k]_z z^\kappa\,e_i e_k .
 \tag{1}
$$
重谱中只依赖每个谱子空间内的迹。**结论：** 在 $\mathcal E_0=\{E\in\mathcal E:\operatorname{tr}QE=0\}$ 上，$\mathcal N$ 的负指数**至多一**。这里负指数是负定子空间的最大维数。对实际候选只需用四阶差商、一个虚拟行列式和七维二次型，无须逐次试探列变分。

## 2. 虚拟秩二行列式

为免负号混淆，以下将 U35 三坐标的第二个改号。写
$$
 J=\begin{pmatrix}0&0&-1/2\\0&1&0\\-1/2&0&0\end{pmatrix},
 \qquad [w,z]=w^T J z,\qquad \delta(w)=[w,w],
 \qquad w(\ell,\tau)=(\ell^2-\tau^2,\ell,1)^T .
$$
方括号有两个向量时指这个 Lorentz 配对，有标量谱点并带下标 $z$ 时为差商。记 $e=(1,0,0)^T$。定义实 $3\times3$ 阵 $F=F(\Theta)$：
$$
 F=P_XP_Y^T-\sum_{i,k}K_{ik}^2 P_i R_k^T+D^2 e_3 e_3^T,
\quad
 \begin{array}{ll}
 P_X=(1,-\operatorname{tr}X,\det X)^T,&P_i=(0,1,-x_{3-i})^T,\\
 P_Y=(1,-\operatorname{tr}Y,\det Y)^T,&R_k=(0,1,-y_{3-k})^T .
 \end{array}
$$
邻域内的 $F(\Xi),D(\Xi)$ 用变动后的坐标。混合列的 U35 测试函数就是
$$
 F_j(\Xi)=w_{1j}^T F(\Xi)w_{2j}-2D(\Xi)\tau_{1j}\tau_{2j},
 \qquad w_{ij}=w(\ell_{ij},\tau_{ij}).
 \tag{2}
$$
纯上列改 $w_{2j}=e,\ \tau_{2j}=0$，纯下对称。亦有 $w(t,0)^T F(\Xi) w(t,0)=\det(tI-\Xi)$。

置
$$
 U=\begin{pmatrix}x_1^2cd+x_2^2ab-Dxv/y\\ x_1cd+x_2ab\\ u\end{pmatrix},\quad
 V=\begin{pmatrix}y_1^2bd+y_2^2ac-Dyu/x\\ y_1bd+y_2ac\\ v\end{pmatrix},
 \qquad \widehat U=\frac U{\sqrt{\delta(U)}},\quad\widehat V=\frac V{\sqrt{\delta(V)}}.
$$
由 U35，$\delta(U)=Nx/y,\ \delta(V)=Ny/x$，且 $b_0=\sum_{\rm mix}h_j\tau_{1j}\tau_{2j}>0$，
$$
 \mathscr R(\Xi)=b_0\big(\widehat U^T F(\Xi)\widehat V-2D(\Xi)\big).
 \tag{3}
$$
右侧 $\widehat U,\widehat V$ 固定在中心的值。下列两个恒等式在任意同类中心（仅需 $x,y,D,N>0$）都成立，不要求来自极值：
$$
 F\widehat V=2D J\widehat U,\qquad F^T\widehat U=2D J\widehat V,\qquad
 \widehat U^T dF[E]\widehat V=2\,dD[E].
 \tag{4}
$$

先设 $uv\ne0$，记 $J_0=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$。取
$$
 (\ell_1^*,\tau_1^*)=(U_2/u,\sqrt{\delta(U)}/u),\qquad
 (\ell_2^*,\tau_2^*)=(V_2/v,\sqrt{\delta(V)}/v).
$$
这里 $\tau_i^*$ 可负。对所有实参数，(2) 都是
$$
 \det\big(\operatorname{diag}(\ell_1 I+\mathrm i\tau_1 J_0,\ell_2 I+\mathrm i\tau_2 J_0)-\Xi\big)
$$
（展开 Schur 补，或利用 $K^TJ_0 K=DJ_0$）。故 (3) 等于虚拟参数的这个行列式乘 $b_0 uv/N$。在中心，
$$
 A_*=\ell_1^*I-X+\mathrm i\tau_1^*J_0,\quad
 \det A_*=-Dxv/(yu),\qquad
 K^T A_*^{-1}K=\ell_2^*I-Y+\mathrm i\tau_2^*J_0.
$$
确实，$\ell_1^*-x_2=xcd/u,\ \ell_1^*-x_1=-xab/u$，代入二阶逆矩阵即得。故虚拟阵秩二，行列式和对全部参数、矩阵的各一阶导数为零。将 $w(\ell,\tau)/\tau$ 看作 $\delta=1$ 双曲面上第三坐标非零部分的局部坐标，切空间是相应向量的配对正交补，导数消失和行列式取零就给 (4)。这些恒等式连续延及 $uv=0$，因为单位化向量用的是严格正的 $\delta$。顺带，在 $uv\ne0$ 时，
$$
 d^2\mathscr R_\Theta[E,E]
 =-\frac{2b_0 D x v^2}{N y}\det(L^* E L),\qquad
 L=\binom{A_*^{-1} K}{I}.
 \tag{5}
$$
这是以 $L$ 作核列、上两坐标为其余列的行列式一合同展开。$uv=0$ 时直接用 (3) 求二次项，无须逆矩阵。

## 3. 真极值强加的二阶符号和等号刚性

设 $Q_j$ 为实际第 $j$ 列 Gram，$r_j$ 为相应的非负标量列。我们证明，对于
$$
 \mathcal C=\{E\in\mathcal E:\operatorname{tr}Q_j E=0\quad(j=1,2,3)\},
 \qquad \mathcal N(E)\ge0\quad(E\in\mathcal C).
 \tag{6}
$$
并且若在 $\mathcal C$ 取零，则对于每列存在实数 $\lambda_j$ 使
$$
 \partial_{\ell_{ij},\tau_{ij}}dF_j[E]
      =\lambda_j\,\partial_{\ell_{ij},\tau_{ij}}F_j
 \quad\text{对每个非零格 }i .
 \tag{7}
$$
两边指参数梯度，并在原数据取值；同一列各格的比例必须一样。

**支撑二次型。** 单个实二阶块 $W$ 记 $\xi=\|W\|_F^2,\ \zeta=\det W$。在 $0<\zeta/\xi\le1/2$ 上，$\|W\|_p^2=\xi f(\zeta/\xi)$。以小大奇异值比 $\rho$ 作参数，$\zeta/\xi=\rho/(1+\rho^2)$。U35 §4 的梯度公式给 $f'=-2\tau/g$；在 $\rho<1$ 有 $f''<0$。确实，令 $\rho=e^{-t},\ \alpha=s-1\in(0,1)$，则
$$
 \tau/g=\frac{\sinh(\alpha t)}
               {\sinh t\,(2\cosh(st))^{\alpha/s}} .
$$
对数导数 $\alpha\coth(\alpha t)-\coth t-\alpha\tanh(st)<0$，因 $z\coth z$ 严增。所以单格切线给
$$
 \ell\|W\|_F^2-2\tau\det W\ \ge\ g\|W\|_p^2 .
 \tag{8}
$$
它连续延至零行列式，负行列式时仅放大左边。原格有正行列式，切线在原格取等。沿任何光滑扰动若差为 $o(\epsilon^2)$，必有 $\zeta/\xi$ 的一阶变化为零：内点用严格二阶导，$\rho=1$ 时该比值本来就在光滑极大点。

混合列的 $g_i=(Br_j)_i/(r_j)_i$ 满足 $\sum g_i t_i^2-t^TBt=B_{12}((r_j)_2t_1-(r_j)_1t_2)^2/((r_j)_1(r_j)_2)$，且 $B_{12}>0$。纯列只看活动的一格。把任意复二向量写成 $z=u_0-\mathrm i v_0$，则 $z^*\mathrm i J_0 z=-2\det[u_0,v_0]$；对实对称阵，复二次式就是两实列二次式之和。于是 (8) 和 G04 共用盖阵表明，(2) 中对应的 Hermitian 阵在中心半正定；纯列仅取活动二阶阵。同一列的实际两实向量给出核向量。核为一维，因为在任一活动格 $\partial_{\ell_i}F_j=\|W_i\|_F^2/h_j>0$（U35 §§2、4）。其伴随矩阵为核向量外积的正倍数。

**移动试探。** 对 $E\in\mathcal C$ 写 $\Xi=\Theta+\epsilon E$。由 U35 的 $-h_jdF_j[E]=\operatorname{tr}Q_j E$ 得 $F_j(\Xi)=O(\epsilon^2)$。每列选一活动格 $i$，把该格 $\ell_i$ 增加
$$
 \eta_j=-h_j F_j(\Xi)/\|W_i\|_F^2+O(\epsilon^3)=O(\epsilon^2)
$$
使新行列式为零（隐函数定理）。取光滑核向量，零处为原向量，例如用伴随矩阵的一列重标；仍得到正行列式的实块 $W_i'$，对应 $Q'_j,r'_j$。由核等式，$\operatorname{tr}\Xi Q_j'-(r_j')^T B r_j'$ 等于
$\eta_j\|W_i'\|_F^2=-h_j F_j(\Xi)+O(\epsilon^3)$ 加上各格 (8) 的非负余差及标量斜率的非负平方项。

因为三个原外积线性无关，有光滑正权 $m_j=1+O(\epsilon)$ 使 $\sum m_j r'_j(r'_j)^T=S$。由全局最大性和 Young 不等式，
$$
 \sum m_j\operatorname{tr}\Xi Q'_j \le \gamma\|\Xi\|_q
     \le 1/s+\operatorname{tr}|\Xi|^q/(Mq).
$$
在零处两次取等，且 $\sum m_j (r'_j)^T B r'_j=1$。这里不要求 $\Xi\succeq0$。

对总谱，令 $\chi_\epsilon(z)=\det(zI-\Xi)$，有
$$
 \frac{\operatorname{tr}|\Xi|^q-\operatorname{tr}\Theta^q}{Mq}
 =-\mathcal L\chi_\epsilon+
   \frac{\epsilon^2}{2M}\sum_{i,k}[\theta_i,\theta_k]_z z^\kappa e_i e_k+o(\epsilon^2).
$$
依 U35 (10) 的 Hermite 插值与 Laurent 展开，仅需在 $\log(\chi_\epsilon/\chi_0)$ 的线性项后保留 $-\epsilon^2(\sum_i e_i/(z-\theta_i))^2/2$；乘匹配 $|z|^q/(Mq)$ 的插值多项式的导数，取负一次系数即是上述差商。匹配到各节点重数阶且至少二阶即可，因为 $q>3$ 且零点若有至多单重（G06）。合并得 (6)，且若 $\mathcal N(E)=0$，所有余差均为 $o(\epsilon^2)$。故每格的 $\det W_i'/\|W_i'\|_F^2$ 和混合列的标量斜率均一阶不动。由 $\|W_i'\|_p^2=\xi_i' f(\zeta_i'/\xi_i')$，同一列各 $\xi_i'$ 的相对一阶变化相同，各 $\zeta_i'$ 也如此。新行列式对各格 $(\ell_i,\tau_i)$ 的梯度，按伴随矩阵公式是同一个光滑正倍数乘 $(\xi_i',-2\zeta_i')$。因 $\eta_j=O(\epsilon^2)$，微分即得 (7)。

## 4. 不靠谱简单性的特征多项式零方向

定义
$$
 P=2\big([U,V]J+(JU)(JV)^T-(JV)(JU)^T\big).
$$
存在唯一 $E_*\in\mathcal E$ 满足
$$
 dF[E_*]=P,\qquad dD[E_*]=N.
 \tag{9}
$$
确实，$E\mapsto(dF[E],dD[E])$ 在 $\mathcal E$ 单射：第一列和第一行先读出 $X,Y$ 的迹及行列式导数，因各有简单谱而确定其对角导数。余下四个独立双线性系数用两组基 $P_i,R_k$ 读出 $K_{ik}^2$ 的导数。若缺一格，靠 $dD$ 和非零互补格恢复。像空间为十维中满足 $dF_{11}=0$ 及 (4) 最后一式的八维子空间。由于
$$
 P\widehat V=2N J\widehat U,\qquad P^T\widehat U=2N J\widehat V,\qquad P_{11}=0,
 \tag{10}
$$
(9) 成立。又 $w(t,0)^T P w(t,0)=0$，故特征多项式在该方向的一阶变化恒零，等价于每个谱子空间内 $E_*$ 的迹为零（用行列式的对数导数）。从而 $E_*\in\mathcal E_0$ 且 (1) 第二项对应的双线性型在 $E_*$ 上消失。

第一项亦然：把 (4) 最后一式中 $E$ 取作固定的 $E_*$，沿任一 $E'\in\mathcal E$ 微分。$\widehat U,\widehat V$ 的变化项因 (10) 和单位化消失，余式由 (3) 即 $d^2\mathscr R[E_*,E']=0$。故 $E_*$ 在 $\mathcal N$ 的根空间中。

若 $\mathcal N|_{\mathcal E_0}$ 有一个二维负定子空间，则 $E_*$ 必在 $\mathcal C$ 内。否则该负定平面加一条根方向所得三维空间必与余维至多二的 $\mathcal C\subset\mathcal E_0$ 有非零交（$\sum Q_j=Q$），交中有负向量，违反 (6)。因此若有这样的负定平面，(7) 必对 $E_*$ 的全部列成立。以下排除。

**纯轴。** 若有纯上列，$dF_j[E_*]=w_1^T P e$。由于 $P_{11}=0$，对 $\tau_1$ 导数为零，而 $\partial_{\tau_1}F_j=-2\tau_1\ne0$，故 $\lambda_j=0$。加上 $dF_j[E_*]=0$ 和对 $\ell_1$ 的导数，即 $Pe=0$。直接展开，
$$
 Pe=(0,\ uV_2-vU_2,\ vU_1-U_2V_2)^T .
$$
若 $v\ne0$，两式给 $uU_1=U_2^2$；若 $v=0$，则 $V_2\ne0$，迫 $u=U_2=0$。均与 $\delta(U)>0$ 矛盾。纯下列由交换两侧和转置同理。

## 5. 全混合：去掉虚拟两轴后的 Lorentz 签名

设皆混合，令
$$
 a_j=w_{1j}/\tau_{1j},\qquad b_j=w_{2j}/\tau_{2j}.
$$
两组皆为 $\delta=1$，第三坐标为正。由 (2) 和 $F_j=dF_j[E_*]=0$，
$$
 a_j^T F b_j=2D,\qquad a_j^T P b_j=2N.
 \tag{11}
$$
在单位双曲面上将 (7) 用于 (9)，如 (4) 的推导，以 (11) 确定法向倍数，得
$$
 \begin{aligned}
 (P-\lambda_j F)b_j&=2(N-\lambda_jD)J a_j,\\
 (P-\lambda_j F)^T a_j&=2(N-\lambda_jD)J b_j .
 \end{aligned} \tag{12}
$$
注意 $F b_j-2D J a_j,\ F^T a_j-2D J b_j$ 各自都不为零：否则 (2) 对相应侧 $\ell$ 的导数为零，违反 §3。

两组 $\{\widehat U,a_1,a_2,a_3\}$ 与 $\{\widehat V,b_1,b_2,b_3\}$ **各自张成三维**。由 U35 的秩一公式（同样更改第二坐标符号），只需证 $\mathcal L(w(t,0)w(t,0)^T)$ 可逆。若次数至多二的多项式 $f$ 满足 $\mathcal L(t^i f)=0$，$i=0,1,2$，则 $t^\kappa f(t)$ 在四点的 Hermite 余式为常数：前三个检验依次消去三、二、一次项。若全为正节点，非零常数要求二次式匹配 $t^{-\kappa}$ 的非零倍数，但它的三阶差商严格非零；常数若为零则显然 $f=0$。有零节点时常数为零，另三个正节点（计重数）仍迫 $f=0$。

若某 $\lambda_j=N/D$，则 $C=P-(N/D)F$ 同时消去 $\widehat V,b_j$，转置亦消去 $\widehat U,a_j$。至少一对独立，否则由 (11) 符号相同，违反 $F b_j\ne 2D J a_j$。因此 $C$ 秩至多一，且 $C_{11}=-N/D$，恰秩一。若另一列 $\lambda_k\ne N/D$，(12) 给 $Cb_k\ne0,\ C^Ta_k\ne0$，故 $a_k^T C b_k\ne0$，违反 (11)。若全部如此异常，则 $C=0$ 由张成性得出，同样不可能。

现在每个 $\lambda_j\ne N/D$，将 (12) 首式左乘 $\widehat U^T$，由 (4)(10) 得
$$
 [\widehat U,a_j]=[\widehat V,b_j]=r_j^*.
$$
设 $z_j=(a_j,b_j)-r_j^*(\widehat U,\widehat V)$，属于四维空间
$\mathcal W=\widehat U^\perp\oplus \widehat V^\perp$（按 $J$ 配对）。在六维空间定义两个对称二次型
$$
 \mathcal B_F(a',b')=(a')^T F b'-D\big(\delta(a')+\delta(b')\big),\qquad
 \mathcal B_P(a',b')=(a')^T P b'-N\big(\delta(a')+\delta(b')\big).
$$
$(\widehat U,\widehat V)$ 在两型的根空间中。因此每个 $z_j$ 由 (11) 在两型都取零，由 (12) 在 $\mathcal B_P-\lambda_j\mathcal B_F$ 的根空间中，且非零（否则违反 $F b_j\ne2DJa_j$）。

**签名关键。** $\mathcal B_F|_{\mathcal W}$ 非退化，签名为三正一负。为证此事，写 $a'=(k_1,l_1,t_1)$、$b'=(k_2,l_2,t_2)$，
$$
 A_i=l_1-x_{3-i}t_1,\quad B_i=l_2-y_{3-i}t_2,\quad
 R_1=P_X^T a',\quad R_2=P_Y^T b'.
$$
这些六个量为独立线性坐标，$\delta(a')=A_1A_2-R_1t_1$，另一侧类似。直接配方给
$$
 \begin{aligned}
 \mathcal B_F={}&(R_1+Dt_2)(R_2+Dt_1)\\
 &-D\left(A_1+\frac{c^2 B_1+d^2 B_2}{D}\right)
       \left(A_2+\frac{a^2 B_1+b^2 B_2}{D}\right)
       +\frac{(acB_1+bdB_2)^2}{D}.
 \end{aligned}
$$
五个线性式独立：先看两个 $k_i$，再看两个 $A_i$，最后 $ac,bd$ 不全零。故在六维的签名为三正二负一零。由 (4)，$\mathcal W$ 与 $\{(a_0\widehat U,b_0'\widehat V)\}$ 彼此 $\mathcal B_F$ 正交，后者限制为 $-D(a_0-b_0')^2$。遂得所言。

若 $\lambda_i\ne\lambda_j$，两型的对称性给 $z_i,z_j$ 关于 $\mathcal B_F$ 正交。三正一负的空间中两条非零正交零向量只能共线（化成三维欧氏内积的 Cauchy 等号）。但共线将迫该方向在 $\mathcal B_F|_{\mathcal W}$ 的根空间中，矛盾。故全部 $\lambda_j=\lambda$。

## 6. 公共比例亦不可能

置
$$
 O=\frac{J^{-1}(P-\lambda F)}{2(N-\lambda D)} .
$$
由 (4)(10)(12)，$O$ 把 $\widehat V,b_j$ 分别映到 $\widehat U,a_j$，其 $J$ 伴随又把它们映回。由张成性 $O^T J O=J$。令 $w=w(t,0)$，则
$$
 [w,Ow]=\frac{-\lambda\det(tI-\Theta)}{2(N-\lambda D)}.
$$
若 $\lambda\ne0$，每个实零点处 $w,Ow$ 是非零、互相正交的 Lorentz 零向量，仍由 Cauchy 等号知 $Ow=cw$，$c\ne0$。故导数 $[w',Ow]+[w,Ow']=(c+c^{-1})[w',w]=0$。四个总谱根全实，因而至多两个不同值。此时 $\Theta$ 满足二次多项式，交叉块给 $XK+KY=\sigma K$，与 $X,Y$ 各有两不同谱值而 $K$ 至少三格非零冲突。

若 $\lambda=0$，上式对所有实 $t$ 取零，故每个 $w(t,0)$ 都是 $O$ 的特征向量。任意三条这样的不同射线张成三维，再取第四条（在前三条基中三坐标均非零）得 $O$ 为标量，因等距且 $a_j,b_j$ 末坐标正只能为 $I$。于是各列 $\ell_{1j}=\ell_{2j},\ \tau_{1j}=\tau_{2j}$。U34 的比值 $\tau/\ell=\sinh((s-1)t)/\sinh(st)$（$\rho=e^{-t}$）随 $\rho\in(0,1]$ 严格增，所以每列两格的 $\rho$、继而 $g$ 都相同。令斜率为 $r$，则 $B_{11}+rB_{12}=B_{22}+B_{12}/r$；$B_{12}>0$ 给至多一个正解，违反三射线独立性。

这就排除了 §4 的二维负定平面，完成证明。

**边界。** (1) 只给必要的惯性检验。没有证明该二次型在剩余总谱与混合权重下一定有两个负方向；正是在这一点上还不能把三列约成两列。虚拟参数不是实际第四个接触列。
