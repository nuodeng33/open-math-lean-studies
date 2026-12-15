# L08e：$q=8/3$ 时任意列、无斜率假设的近正交支撑

**定理。** 取 $q=8/3$，$p=q/(q-1)=8/5$。给定 $0<\delta\le1$，存在仅依赖 $\delta$ 的 $\varepsilon>0$，使任意非负实两行定权表 $V$，两行非零、欧氏长度比在 $[\delta,\delta^{-1}]$ 且行夹角余弦 $h\le\varepsilon$ 时，满足
$$
 \boxed{\quad
  \|T\|_q^q\le\sum_I\Lambda_{ij}\|T_{ij}\|_q^q,\qquad
  \|W\|_p^p\ge\sum_I\Lambda_{ij}^{1-p}\|W_{ij}\|_p^p .
 \quad}\tag{1}
$$
这里 $I=\{(i,j):V_{ij}>0\}$，$\Lambda_{ij}=J_q(V)_{ij}/V_{ij}^{q-1}$，$J_q(V)=(VV^t)^{1/3}V$；$T,W$ 为相容有限复矩形块表，要求 $T$ 在 $I$ 外为零，不限制 $W$。$h>0$ 时，上界取等恰为补零及逐行逐列酉变换后的 $V\otimes Y$。$h=0$ 时允许两行独立取等。取 $V=C_q(T)$ 给原上界。对偶下界是定权结论，不等同于任意低指数原表的比较。

相对于 [L08c](L08c-two-cluster-lift.md)，这里在一个指数下彻底去掉“仅有两簇相近斜率”：可以有任意多的中间方向、极小质量、纯轴或跨越任意尺度的混合列，尺寸和秩不受限。仅要求行尺度比及余弦条件，不限于极值。关键是对偶迹幂恰为四次，有精确正四次余项；三次差商的列分摊见 [L08d](L08d-harmonic-allocation.md)。经典证明，未 Lean，未主张首创。

## 1. 记号及四次对偶

由缩放写 $V_{1j}=a u_j,\ V_{2j}=d v_j$，$a,d\in[\delta,1]$，$u,v$ 为非负欧氏单位向量，$h=\sum u_jv_j$。可删全零列。$h=0$ 时两行输入互不交叠，逐行用 Gram 的 Schatten $4/3$ 范数三角和标量 Jensen 即可。以下设 $0<h\ll1$，隐常数只依赖 $\delta$。令
$$
 M=(VV^t)^{1/3}=\begin{pmatrix}A&k\\k&B\end{pmatrix},\quad
 H_0=A^2+AB+B^2,\quad H=H_0+k^2 .
$$
标量差商或直接取三次幂给 $A,B\asymp1,\ k\asymp h>0$，且
$$
 a^2=A^3+(2A+B)k^2,\quad d^2=B^3+(2B+A)k^2,\quad ad h=k H .\tag{2}
$$
设 $w_{ij}=V_{ij}J_q(V)_{ij}$，各活跃权正。写 $T_{ij}=V_{ij}W_{ij}'$，下称 $W_{ij}'$ 为形状，未用槽任取。把所有块补为同阶。置 $F(U)=\operatorname{tr}|U|^q$。对任意半正定 $R$ 写作
$$
 R=\begin{pmatrix}A P&k C\\ k C^*&B Q\end{pmatrix},
 \qquad P,Q\succeq0,\qquad X=P^{3/2},\quad Y=Q^{3/2}.
$$
为证上界只需证明
$$
 \Psi=\frac1{k^2H}\left[
  \tfrac14\operatorname{tr}R^4+\tfrac34\sum_{ij}w_{ij}F(W_{ij}')
                          -\operatorname{tr}R TT^*\right]\ge0.\tag{3}
$$
事实上 $\sup_{R\succeq0}(\operatorname{tr}R TT^*-\tfrac14\operatorname{tr}R^4)=\tfrac34 F(T)$，由 Hölder 及 $R=(TT^*)^{1/3}$ 取等。

约定
$$
 K_X(N)=\tfrac14 F(X)+\tfrac34 F(N)-\operatorname{tr}P NN^*,\quad
 b_X(N)=F(N)-F(X)-q\operatorname{Re\,tr}X^{q-1}(N-X).
$$
对 $Y,Q$ 亦同。后面使用
$$
\begin{aligned}
 &\tfrac34 b_X(N)=K_X(N)+\operatorname{tr}P(N-X)(N-X)^*,\\
 &K_X(N)\asymp\|(NN^*)^{2/3}-P^2\|_2^2\ge0,\quad
 K_X(N)\asymp b_X(N)\quad(N\succeq0),\\
 &b_X(N)\asymp F(N-X)+\operatorname{tr}P[(N-X)(N-X)^*+(N-X)^*(N-X)].\tag{4}
\end{aligned}
$$
首式直接展开。第二行由 $X,(NN^*)^{1/2}$ 两谱基标量比较：各标量余量齐次，归一到两谱值和一后，唯一零点在相等处，且均有正二阶系数。末式见 [L08](L08-triangular-stability.md) 式 (7) 沿线段积分，亦可用 L08c 式 (2)；$b$ 有不依赖尺寸的准三角和反向比较。另用
$$
 \|D-E\|_4^4\lesssim\|D^2-E^2\|_2^2\quad(D,E\succeq0),\tag{5}
$$
例如 Schatten 四次幂的中点 Clarkson 及切平面把左侧控制于四次幂的一阶余差，后者的双谱基标量比较即右侧。本文 $\|\cdot\|_2$ 是 Hilbert–Schmidt 范数。

## 2. 主槽和弱槽

先约定每个混合列的位置规则。若 $a u_j\le d v_j$，记 $j\in E$，弱槽在上、主槽在下；否则 $j\in G$，两槽互换。置
$$
 \rho_j=\frac{u_jv_j}h,\qquad
 z_j=\frac{A a u_j}{k d v_j},\quad m_j=\frac{B d v_j}{k a u_j}
 \quad (j\in E).
$$
对 $G$ 组**一律交换两行**，即 $A,B$、$a u_j,d v_j$、$P,Q$、$X,Y$ 对调，$C$ 换为 $C^*$，定义相应的 $z_j,m_j$；以下写“按组求和”均包含这一约定。于是
$$
 \sum\rho_j=1,\quad m_j\gtrsim1/k,\quad z_j m_j=AB/k^2,\qquad
 \sum_E\rho_j/z_j\le\frac{d^2}{A H},\quad
 \sum_G\rho_j/z_j\le\frac{a^2}{B H}.
$$
由 (2)，末两式分别为 L08d 式 (1) 的上界（参数用 $A/B$）乘 $1+O(k^2)$。故小 $h$ 时可取该引理的 $r_j,\theta_j,d_j(x,y)$。纯轴列不参与分摊。

每个混合列作独立右酉使主槽形状 $D_j=Y+\Delta_j\succeq0$，弱槽记 $N_j$。这里和以下一般写 $E$ 的公式，对 $G$ 始终用上述交换。纯轴列的唯一活跃形状也可取半正定。置
$$
 \mathcal Q(C)=A^2\|P C\|_2^2+AB\operatorname{tr}P C Q C^*
                  +B^2\|C Q\|_2^2,\quad
 \omega_X=\frac{A(2A+B)}{H_0},\quad\omega_Y=\frac{B(2B+A)}{H_0}.
$$
定义主式
$$
\begin{aligned}
 \mathcal E={}&\frac{\mathcal Q(C)}{H_0}
      -\tfrac14[\omega_X F(X)+\omega_Y F(Y)]\\
 &+\sum_{j\ {\rm mixed}}\rho_j
   \left[z_j K_X(N_j)+\tfrac34(F(N_j)+F(Y))
                 -2\operatorname{Re\,tr}C^*N_jY\right].\tag{6}
\end{aligned}
$$
第一行始终用原始上下排列，第二行按组求和。由 (2)、(3)，有**精确恒等式**
$$
\begin{aligned}
 \Psi={}&\mathcal E+\Omega+\Psi_{\rm axis}\\
 &+\sum_{j\ {\rm mixed}}\rho_j
   \left[m_j K_Y(D_j)+\tfrac34 b_Y(D_j)
     -2\operatorname{Re\,tr}\Delta_j^*(C^* N_j-Y^{5/3})\right],\tag{7}\\
 \Omega={}&\frac{k^2}{H}\left[
   \frac{\omega_X}4\|CC^*-P^2\|_2^2+
   \frac{\omega_Y}4\|C^*C-Q^2\|_2^2+
   \frac{AB}{2H_0}\|PC-CQ\|_2^2\right]\ge0 .
\end{aligned}
$$
验证：$\operatorname{tr}R^4=A^4F(X)+B^4 F(Y)+4k^2\mathcal Q(C)+2k^4\|C\|_4^4$。
第一行标量权 $w_{1j}=A a^2 u_j^2+k ad u_jv_j$，第二行同理。把 $A a^2 u_j^2$ 项及相应对角迹配成 $K_X$，总常数改变量为
$(A^4-A a^2)F(X)/(4k^2H)=-A(2A+B)F(X)/(4H)$，下行同理。纯轴给的 $\Psi_{\rm axis}$ 是 $A a^2u_j^2 K_X(W_{1j}')/(k^2H)$ 或下行对应非负项之和。对混合列，主槽在 $Y$ 展开，$\tfrac34 q=2$ 给 (7) 的一次项。最后把 $1/H$ 改为 $1/H_0$ 后剩下
$$
 \frac{k^2}{H}\left[\tfrac12\|C\|_4^4+
      \tfrac14(\omega_X F(X)+\omega_Y F(Y))-\mathcal Q(C)/H_0\right]=\Omega
$$
由配平方得到，使用 $\omega_X+\omega_Y=2$。这里 $C$ 是任意非对角测试块，未假设正定或同谱。

## 3. 从谱对恢复两行形状

在 $P,Q$ 的谱基下写 $x,y$ 为相应谱值，分量 $N_{xy},C_{xy}$ 带指标求和（重谱按基向量计重）。逐列略去 $j$，置
$$
 \Phi=(\theta x^4+(1-\theta)y^4)^{1/4},\quad
 I_N=\tfrac14[\theta F(X)+(1-\theta)F(Y)]+\tfrac34 F(N)
                                  -\sum_{x,y}\Phi\, |N_{xy}|^2.
$$
有 $I_N\ge0$。确实由 [L06](L06-diagonal-hessian.md) 式 (7) 的三线插值，
$$
 \sum\Phi |N_{xy}|^2\le
       [\theta F(X)+(1-\theta)F(Y)]^{1/4} F(N)^{3/4}.
$$
可直接以 $N$ 的 SVD 将奇异值替换为 $\sigma^{q(1-z)/2}$，零奇异值置零，逐项乘 $(\theta x^4+(1-\theta)y^4)^{z/2}$，零权置零；在条带两边取 Hilbert–Schmidt 范数，实部为一时用替换前述奇异值后的算子范数不超过一。在 $z=1/4$ 求值得上式，再用 Young 即可。

记 $d'=d_j(x,y)$（非标量行长度 $d$），定义
$$
 T_j'=(1+z_j) I_{N_j}+
          \sum_{x,y} d'\left|N_{xy}-\frac{y^{3/2}}{d'} C_{xy}\right|^2,
 \qquad D_0=\|PC-CQ\|_2^2 .
$$
双零谱对涉及的比值、加权项置零。由 L08d 式 (2)–(3) 有
$$
             \mathcal E\ge\sum_j\rho_j T_j'+c_*D_0 .\tag{8}
$$
事实上 (6) 方括号配平方后恰等于
$$
 T_j'+\tfrac14[r_j F(X)+(2-r_j)F(Y)]-\sum_{x,y}\frac{y^3}{d'}|C_{xy}|^2.
$$
标量形状系数与 (6) 第一行的负项相消。$G$ 组在原谱次序中用 $x^3/d_j(y,x)$。$\mathcal Q(C)/H_0$ 的逐项权正好是 L08d 式 (2) 右侧的首项。于是得到 (8)，包括两谱任一失秩情形。

以下仍按组交换。对每列有
$$
 z_j K_X(N_j)+K_Y(N_j^*)+
                  \|(N_j-C Q^{1/2})Q^{1/2}\|_2^2\lesssim T_j'+D_0 .\tag{9}
$$
为看清误差，令 $J=d'+r_j x-(1+r_j)y$。则
$$
 (z_j-r_j)K_X(N_j)+(1+r_j)K_Y(N_j^*)
       =(1+z_j) I_{N_j}+\sum J |N_{xy}|^2 .
$$
由 L08d 式 (9)，$J\lesssim d'$、$J y^3/(d')^2\lesssim(x-y)^2$，将 $N$ 按 $T_j'$ 中的平方拆开即得前两项；这里 $z_j-r_j\gtrsim z_j$。最后一项同样拆开，用 $y\lesssim d'$ 和 $y^2(1-y/d')^2\lesssim(x-y)^2$。

由 L08d 式 (3) 可选一列 $z_j\gtrsim1$ 且 $T_j'\lesssim\mathcal E$。必要时交换两行，设该列属于 $E$。在保持主槽正半定的规范下，可再用上行酉使该列 $N_j\succeq0$；所有以上形状和 $R$ 同步变换。具体地上行左乘 $U$，所有 $G$ 组输入右乘 $U^*$ 以保持其主槽正半定，上行纯轴槽同理；$P\mapsto UPU^*$、$C\mapsto UC$。式 (8)–(9) 的数值不变，因为其谱对平方和按相应谱基同步变换。

对选定列 $N=N_j$，(9)、(4) 给 $b_X(N)+b_Y(N)\lesssim\mathcal E$。从而
$$
 \begin{aligned}
 b_X(Y)+\|P^2-Q^2\|_2^2+\|P(P-Q)\|_2^2+\|(P-Q)Q\|_2^2&\lesssim\mathcal E,\\
 \|(C-Q)Q\|_2^2+\|P(C-P)\|_2^2&\lesssim\mathcal E . \tag{10}
 \end{aligned}
$$
第一行由准三角及正阵两谱基比较；后三个平方项在相应谱对的系数分别为 $(x^2-y^2)^2,x^2(x-y)^2,y^2(x-y)^2$。第二行用
$(C-Q)Q=(C Q^{1/2}-N)Q^{1/2}+(N-Y)Q^{1/2}$，
$P(C-P)=(PC-CQ)+(C-Q)Q+Q^2-P^2$。这些界在交换两行后仍成立。

逐列置 $V_j'=T_j'+\mathcal E$，有 $\sum\rho_j V_j'\lesssim\mathcal E$。由 (9)–(10)，对每列
$$
 b_Y(N_j)\lesssim V_j',\qquad
 \|P(C-Q)\|_2^2\lesssim\mathcal E,\qquad
 k^2\|C-Q\|_4^4\lesssim\mathcal E+\Omega .\tag{11}
$$
第一式使用 $b_Y(N)=b_Y(N^*)$，在 (4) 取 $N^*$，另需 $\|(N-Y)Q^{1/2}\|_2^2$，由 (9)、(10) 直接得到。第二式由 (10)。第三式用
$$
 (C-Q)(C-Q)^*=CC^*-Q^2-(C-Q)Q-Q(C-Q)^*
$$
及 (7) 中 $\Omega$ 的第一项、(10) 即得。以上均未把不同谱基的算子视为可交换。

## 4. 余项吸收：两槽所带权的乘积才有足够阶数

置 $M_j'=m_j b_Y(D_j)$，$\mathcal L_j=V_j'+M_j'+\Omega$。我们证明
$$
 |\operatorname{tr}\Delta_j^*(C^* N_j-Y^{5/3})|
          \lesssim k^{1/4}\mathcal L_j .\tag{12}
$$
仍略去下标，写 $N=N_0 U$，$N_0=(NN^*)^{1/2}$、$U$ 酉，零核上任意补齐。拆为
$$
 C^*N-Y^{5/3}=Q(N-Y)+(C^*-Q)(N_0-X)U+(C^*-Q)XU .
$$

第一项，与 $\Delta$ 配对由 Hilbert–Schmidt Cauchy–Schwarz、(4)、(11) 至多
$C_0 m_j^{-1/2}(M_j' V_j')^{1/2}\lesssim k^{1/2}\mathcal L_j$。

第二项，$F(N_0-X)\lesssim K_X(N)\lesssim V_j'/z_j$，用 (11) 及指数 $4,8/3,8/3$ 的 Hölder，得到
$$
 \|C-Q\|_4\,\|N_0-X\|_q\,\|\Delta\|_q
 \lesssim k^{-1/2}(m_j z_j)^{-3/8}\mathcal L_j
 \lesssim k^{1/4}\mathcal L_j .
$$
此处用了 $m_j z_j=AB/k^2$，单独的 $m_j\gtrsim1/k$ 并不足够。

第三项，用 $X=P^{3/2}$，绝对值不超过
$$
 \|P(C-Q)\|_2\,\|P^{1/2} U\Delta^*\|_2 .
$$
首因子由 (11) 控制。由 (4)、(5)、(9) 与 $N=N_0 U$，
$$
 \|U^* P U-Q\|_4^4
 \lesssim\|P-N_0^{2/3}\|_4^4+\|U^* N_0^{2/3}U-Q\|_4^4
 \lesssim (1+1/z_j)V_j' .
$$
于是
$$
\begin{aligned}
 \|P^{1/2} U\Delta^*\|_2^2
 &\le\operatorname{tr}Q\Delta^*\Delta+
                 \|U^*PU-Q\|_4\,\|\Delta\|_{8/3}^2\\
 &\lesssim [m_j^{-1}+(1+1/z_j)^{1/4}m_j^{-3/4}]\mathcal L_j
 \lesssim k^{3/4}\mathcal L_j.
\end{aligned}
$$
末步因 $z_j^{-1/4}m_j^{-3/4}=(m_j z_j)^{-1/4}m_j^{-1/2}\lesssim k$。这给第三项 $O(k^{3/8}\mathcal L_j)$，证明 (12)。

将 (12) 乘 $\rho_j$ 按组求和，使用 $K_Y(D_j)\gtrsim b_Y(D_j)$，由 (7)、(8)，在 $k$ 足够小时得到
$$
             \Psi\gtrsim \mathcal E+\Omega+\Psi_{\rm axis}
                               +\sum_j\rho_j M_j'\ge0 .
$$
若上界取等，取 (3) 的最优 $R$。则 (10) 迫 $X=Y$；(11) 和 $M_j'=0$ 迫所有混合列的两槽形状相同；纯轴列由非负余差及正形状同样得到。反向代入张量即可。对偶下界由支撑 $I$ 上的实迹配对取对偶得到；缺失槽上不对 $W$ 加限制。证毕。

**未覆盖范围。** 本文没有把 $q=8/3$ 当成对所有指数的连续延拓起点，未证明任意两行尺度比的统一角宽，也不涉及余弦远离零的一般表。四次余项和 L08d 的标量切线均是实质输入。

