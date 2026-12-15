# L08g：$8/3\le q\le3$ 的任意列近正交支撑

**定理。** 固定 $8/3\le q\le3$、$p=q/(q-1)$、$0<\delta\le1$。存在 $\varepsilon=\varepsilon(q,\delta)>0$，使每个非负两行标量表 $V$，只要两行非零、欧氏长度比在 $[\delta,\delta^{-1}]$、行夹角余弦 $h\le\varepsilon$，就满足下述定权比较。记 $I=\{(i,j):V_{ij}>0\}$、$J_q(V)=(VV^t)^{q/2-1}V$，$\Lambda_{ij}=J_q(V)_{ij}/V_{ij}^{q-1}$，则
$$
 \boxed{\qquad
 \|T\|_q^q\le\sum_I\Lambda_{ij}\|T_{ij}\|_q^q,\qquad
 \|W\|_p^p\ge\sum_I\Lambda_{ij}^{1-p}\|W_{ij}\|_p^p .
 \qquad}\tag{1}
$$
$T,W$ 为任意相容有限复矩形块表，$T$ 在 $I$ 外为零，$W$ 不受此限制。每个在用权严格正。$h>0$ 时上界取等恰为补零及逐行逐列酉变换后的 $V\otimes Y$。取 $V=C_q(T)$ 即得原上界；对偶只给定权下界，不能据此跳到任意低指数原输入。全程不限列数、各列质量、纯轴、各斜率、秩和块尺寸。

本篇将 [L08e](L08e-near-orthogonal-all-columns.md) 从单个指数扩到连续区间。$q=8/3$ 已由该稿证明；其余指数对偶迹幂不再恰为四次。以下以 [L08f](L08f-continuous-allocation.md) 的连续分摊为输入，先保留主式的形状亏量，后以 resolvent 积分和双谱交换子控制**没有绝对误差的**非整数余差。无需对称性猜想、Signed 或 Opposite 的外部结论。经典证明，标量多项式证书见 L08f，未 Lean，未主张首创。

## 1. 对偶展开及各组

以下取 $8/3<q\le3$，置
$$
 K=2/(q-2)\in[2,3),\quad t=K+1\in[3,4),\quad
 \nu=(t-2)/2,\qquad q=2t/(t-1),\quad F(X)=\operatorname{tr}|X|^q.
$$
标量表的转置在下文记为 $\top$。隐常数只依赖 $q,\delta$。如 L08e §1，写两行为 $a u^\top,d v^\top$，$a,d\in[\delta,1]$，$u,v$ 为非负单位向量，$h=u^\top v$。$h=0$ 时分别用逐行 Gram 三角及 Jensen；以下只看充分小的 $h>0$。令
$$
 M=(VV^\top)^{1/K}=\begin{pmatrix}A&k\\k&B\end{pmatrix},
 \qquad
 H_0=\frac{A^K-B^K}{A-B},\quad H=\frac{ad h}{k},
 \quad U=\frac{a^2-A^K}{k^2},\quad V'=\frac{d^2-B^K}{k^2}.
$$
划分差商一律用连续延拓。$A,B\asymp1,\ k\asymp h$，且由 $M^K=VV^\top$ 的二阶矩阵函数展开，
$$
 H=H_0+O(k^2),\qquad U=\partial_A H_0+O(k^2),\quad V'=\partial_B H_0+O(k^2).
$$
例如 $(M^K)_{11}$ 的二阶项为 $k^2[A,A,B]x^K=k^2\partial_A H_0$，可先对多项式相乘，再在固定正谱紧区间内用解析幂级数；奇偶性给所列误差。置
$\omega_X=A\partial_A H_0/H_0,\ \omega_Y=B\partial_B H_0/H_0$，二者和为 $K-1$。

将各块补至同阶，写 $T_{ij}=V_{ij}W'_{ij}$。对任意半正定阵
$$
 R=\begin{pmatrix}A P&k C\\k C^*&B Q\end{pmatrix},
 \qquad X=P^{K/2},\quad Y=Q^{K/2},
$$
只需证明
$$
 \Psi=\frac{ \operatorname{tr}R^t/t+(1-1/t)\sum_{ij}V_{ij}J_q(V)_{ij}F(W'_{ij})
                           -\operatorname{tr}R TT^*}{k^2 H}\ge0,\tag{2}
$$
因为对偶最优取 $R=(TT^*)^{1/K}$。用 $b_X(N)=F(N)-F(X)-DF_X[N-X]$ 及
$$
 K_X(N)=t^{-1}F(X)+(1-1/t)F(N)-\operatorname{tr}P NN^* .
$$
如 L08e 式 (4)–(5)，
$$
\begin{aligned}
 &(1-1/t)b_X(N)=K_X(N)+\operatorname{tr}P(N-X)(N-X)^*,\\
 &K_X(N)\asymp\|(NN^*)^{q/4}-P^{t/2}\|_2^2,\qquad
 K_X(N)\asymp b_X(N)\quad(N\succeq0),\\
 &\|D-E\|_t^t\lesssim\|D^{t/2}-E^{t/2}\|_2^2
           \asymp\sum_{x,y}(x-y)^2(x+y)^{t-2}|\langle e_x,f_y\rangle|^2
                   \quad(D,E\succeq0).\tag{3}
\end{aligned}
$$
末行中 $x,e_x$ 和 $y,f_y$ 是 $D,E$ 的谱对。各标量比较按双谱基展开；末行首项用 Schatten $t$ 次幂的中点 Clarkson 及切平面控制于一阶余差（如 [L10](L10-signed-projection.md) §1），再作同一双谱比较。$b_X$ 仍满足 [L08c](L08c-two-cluster-lift.md) 式 (2)。

完全采用 L08e 的分组：混合列 $a u_j\le d v_j$ 归 $E$，其余混合列归 $G$，纯轴另计。$E$ 组令
$$
 \rho_j=u_jv_j/h,\qquad z_j=A a u_j/(k d v_j),\quad m_j=B d v_j/(k a u_j).
$$
将上槽（弱槽）形状记作 $N_j$，主槽形状经右酉定成 $D_j=Y+\Delta_j\succeq0$。$G$ 组一律交换两行记号，故弱槽在下，$C$ 换为 $C^*$。两组都满足 $m_j\gtrsim1/k,\ m_j z_j=AB/k^2$。由
$\sum_E\rho_j/z_j\le d^2/(AH)=(1+O(k^2))B^K/(A H_0)$ 及另一组同式，可用 L08f 的分摊（标量参数 $A/B$，因为 $H_0=B^{K-1} G_K(A/B)$）。

令 $x,y$ 为 $P,Q$ 谱值，谱基重叠矩阵 $I_{xy}=\langle e_x,f_y\rangle$；用 $C_{xy}$ 表示在相同两谱基下的分量。置
$$
 L(x,y)=[Ax,By]u^K,\quad
 \mathcal Q(C)=\sum_{x,y} L(x,y)|C_{xy}|^2,\qquad
 \mathcal R(P,Q,C)=\frac{\operatorname{tr}R^t-A^t F(X)-B^t F(Y)}{t k^2}
                       -\mathcal Q(C).
$$
这里 $[a,b]u^K$ 是 $u\mapsto u^K$ 的一阶差商。注意 $L(x,y)\asymp(x+y)^{t-2}$。定义
$$
\begin{aligned}
 \mathcal E={}&\frac{\mathcal Q(C)}{H_0}
    -\frac{\omega_X F(X)+\omega_Y F(Y)}t\\
 &+\sum_{j\ {\rm mixed}}\rho_j
 \left[z_jK_X(N_j)+(1-1/t)(F(N_j)+F(Y))-2\operatorname{Re\,tr}C^*N_jY\right],\\
 H\Omega={}&\mathcal R(P,Q,C)-\frac{H-H_0}{H_0}\mathcal Q(C)
             -\frac{AU-H\omega_X}{t}F(X)-\frac{BV'-H\omega_Y}{t}F(Y).
 \tag{4}
\end{aligned}
$$
前两行中的混合列按组交换；其它项均按原始排列。由同 L08e 式 (7) 的直接整理，
$$
\begin{aligned}
\Psi=\mathcal E+\Omega+\Psi_{\rm axis}
 +\sum_{j\ {\rm mixed}}\rho_j\big[
 m_j K_Y(D_j)+(1-1/t)b_Y(D_j)
      -2\operatorname{Re\,tr}\Delta_j^*(C^*N_j-Y^{q-1})\big].
 \tag{5}
\end{aligned}
$$
$\Psi_{\rm axis}$ 是纯轴上的 $A a^2u_j^2 K_X(W'_{1j})/(k^2H)$ 或下行对应量之和。核对常数：在上行配出 $K_X$ 后，余下 $F(X)$ 的系数为 $(A^t-Aa^2)/(tk^2H)=-AU/(tH)$；一次项系数由 $(1-1/t)q=2$ 给出。

## 2. 无维的谱权和相位恢复

以下给出从 L08e §3 变到非整数幂时所需的所有尺度。对单列略下标，取 L08f 的 $\theta,d_j,\Phi_j$，令
$$
 I_N=t^{-1}[\theta F(X)+(1-\theta)F(Y)]+(1-1/t)F(N)
                         -\sum_{x,y}\Phi_j(x,y)|N_{xy}|^2\ge0 .
$$
非负性是 [L06](L06-diagonal-hessian.md) 式 (7) 的三线插值在 $1/t$ 处，再用 Young，正如 L08e §3。置
$$
 T_j'=(1+z_j)I_N+
             \sum_{x,y} d_j(x,y)\left|N_{xy}-\frac{y^{K/2}}{d_j(x,y)}C_{xy}\right|^2,
 \quad D_0=\|P^\nu C-C Q^\nu\|_2^2 .
$$
双零谱对的比值和相应加权量置零。配平方后，(4) 混合列的方括号为
$$
 T_j'+[r_j F(X)+(K-1-r_j)F(Y)]/t-\sum_{x,y}y^K|C_{xy}|^2/d_j(x,y).
$$
由 L08f 式 (1)，
$$
 \mathcal E\gtrsim \sum_j\rho_j T_j'+D_0,\qquad
 z_j K_X(N_j)+K_Y(N_j^*)+\|(N_j-C Q^{(K-2)/2})Q^{1/2}\|_2^2
                          \lesssim T_j'+D_0.\tag{6}
$$
确实 $(x^\nu-y^\nu)^2\asymp(x-y)^2(x+y)^{K-3}$；$L(x,y)/H_0$ 等于 L08f 主式的首项。第二式如 L08e (9)：$(z_j-r_j)K_X+(1+r_j)K_Y$ 等于 $(1+z_j)I_N+\sum J_j|N_{xy}|^2$（$K_Y$ 取 $N_j^*$），再把 $N_{xy}$ 按 $T_j'$ 中的平方拆开，使用 L08f 式 (2)。对最后的平方项，所需余量恰为 $y^{K-1}(1-y/d_j)^2$。当 $K=2$，$Q^0$ 取单位阵。

取一列 $z_j\gtrsim1,\ T_j'\lesssim\mathcal E$，存在性由 L08f 的质量下界。必要时交换两行，令此列在 $E$。同步用上行酉及 $G$ 组各列输入的逆酉，使选定列的 $N_j\succeq0$ 且所有主槽仍正半定（如 L08e §3）。由 (3)、(6) 对选定列，$b_X(Y)+\|P^{t/2}-Q^{t/2}\|_2^2\lesssim\mathcal E$。再用
$$
 (C-Q)Q^\nu=(C Q^{(K-2)/2}-N_j)Q^{1/2}+(N_j-Y)Q^{1/2}
$$
及 $P^\nu(C-Q)=(P^\nu C-CQ^\nu)+(C-Q)Q^\nu+Q^{1+\nu}-P^\nu Q$。最后两项之差按双谱基用 (3) 控制。由此得
$$
 \begin{aligned}
 \mathcal D&=\|P^{t/2}-Q^{t/2}\|_2^2\lesssim\mathcal E,\\
 \|C-Q\|_*^2+\|C-P\|_*^2+\|C-C_0\|_*^2&\lesssim\mathcal E,\quad C_0=P^{1/2}Q^{1/2},\\
 \|D\|_*^2&:=\sum_{x,y}(x+y)^{t-2}|D_{xy}|^2
                       \asymp \|P^\nu D\|_2^2+\|D Q^\nu\|_2^2 .
 \tag{7}
 \end{aligned}
$$
其中 $\|P-Q\|_*^2+\|C_0-Q\|_*^2\lesssim\mathcal D$ 只需 $y(\sqrt x-\sqrt y)^2\le(x-y)^2$。星号量可能为半范数。全部界在交换后仍成立。对每列置 $V_j'=T_j'+\mathcal E$，则 $\sum\rho_j V_j'\lesssim\mathcal E$；由 (3) 对 $N_j^*$ 及 (6)、(7)，
$$
                         b_Y(N_j)\lesssim V_j'.\tag{8}
$$
这一步需右侧平方量 $\|(N_j-Y)Q^{1/2}\|_2^2$，由 (6) 加上 $\|(C-Q)Q^\nu\|_2^2$ 即可。

**用半正定性代替四次强余量。** 对 $D=C-Q$ 的奇异值 $\sigma_i$ 与两组单位奇异向量 $u_i,v_i$，由 $R\succeq0$，
$$
 k\sigma_i\lesssim \langle u_i,P u_i\rangle+\langle v_i,Q v_i\rangle
                        +k|\langle u_i,(P-Q)u_i\rangle|.
$$
事实上分别用 $|k u_i^*C v_i|^2\le AB(u_i^*P u_i)(v_i^*Q v_i)$ 及正阵 $Q$ 的 Cauchy–Schwarz。取 $t-2\ge1$ 次幂，用标量谱 Jensen，乘 $\sigma_i^2$ 求和，再用 Hölder，得到
$$
 k^{t-2}\|D\|_t^t\lesssim
 \|D\|_*^2+k^{t-2}\|P-Q\|_t^{t-2}\|D\|_t^2 .
$$
由 Young 吸收及 (3)、(7)，
$$
                       k^{t-2}\|C-Q\|_t^t\lesssim\mathcal E.\tag{9}
$$

## 3. 非整数迹余量：只损失相对的 $O(k^2)$

本节证明
$$
                            \Omega\ge-C_1 k^2\mathcal E.\tag{10}
$$
当 $t=3$，$M^2$ 和 $\operatorname{tr}R^3$ 直接相乘给 $\Omega=0$。以下 $3<t<4$。

### 3.1 迹余差是关于交叉块的凸幂级数

取 $d_t=\sin(\pi(t-3))/\pi>0$，
$S_\lambda=(AP+\lambda I)^{-1},\ T_\lambda=(BQ+\lambda I)^{-1}$。有
$$
 \mathcal R(P,Q,C)=d_t\sum_{n\ge2}\frac{k^{2n-2}}n
   \int_0^\infty\lambda^{t-1}
          \|S_\lambda^{1/2} C T_\lambda^{1/2}\|_{2n}^{2n}\,d\lambda .\tag{11}
$$
证明：用 $x^t=d_t\int_0^\infty\lambda^{t-4}x^4/(x+\lambda)\,d\lambda$。
在 $R$ 中以 $k$ 作变量，从迹中扣去零阶和二阶项，奇次项由符号对称为零。二阶项是 $t k^2\mathcal Q(C)$，直接用 $x^t$ 的导数差商（Hermitian 谱基迹 Hessian）。因
$x^4/(x+\lambda)=x^3-\lambda x^2+\lambda^2 x-\lambda^3+\lambda^4/(x+\lambda)$，
扣除后只剩逆矩阵的四阶以上偶次项。更明确地，对每个 $\lambda>0$ 有
$\|k S_\lambda^{1/2} C T_\lambda^{1/2}\|_{\rm op}<1$
（由 $R+\lambda I\succ0$ 的 Schur 补）。其第 $2n$ 阶逆阵迹项等于
$$
 -\frac{k^{2n}}n\partial_\lambda\,\operatorname{tr}(S_\lambda C T_\lambda C^*)^n,
$$
由分块逆的几何级数及迹循环即得；各项非负。先在 $\ker P,\ker Q$ 的正交补上计算，因 $R\succeq0$ 使 $C$ 在被删核行列为零。对此固定输入，零点附近正对角部分可逆，二阶求导与积分可交换：低端由此谱隙，高端由 $x^4/(x+\lambda)$ 在有界谱上的至二阶导数均为 $O(1/\lambda)$。此谱隙不进入后续常数。对 $n\ge2$ 用非负项积分，逐项分部积分，边界项在零端及无穷端都为零（高端 $t-2n<0$）。除以 $t k^2$ 即得 (11)，亦含实际 $R$ 失秩时。

右侧逐项是关于 $C$ 的凸函数。在 $C_0=P^{1/2} Q^{1/2}$ 处取切线：
$$
 \mathcal R(P,Q,C)\ge \mathcal R(P,Q,C_0)
                          +2\operatorname{Re\,tr}(C-C_0)^*D_1 .\tag{12}
$$
写 $U_\lambda=P S_\lambda,\ V_\lambda=Q T_\lambda$，二者算子范数一致有界。则
$$
\begin{aligned}
 \mathcal R(P,Q,C_0)
   &=d_t\sum_{n\ge2}\frac{k^{2n-2}}n\int_0^\infty
                   \lambda^{t-1}\operatorname{tr}(U_\lambda V_\lambda)^n\,d\lambda,\\
 D_1&=d_t\sum_{n\ge2} k^{2n-2}\int_0^\infty\lambda^{t-1}
     S_\lambda P^{1/2}(V_\lambda U_\lambda)^{n-1} Q^{1/2} T_\lambda\,d\lambda .
\end{aligned}
$$
确实 $k<\sqrt{AB}$ 保证测试点可用；对各项先取切线，再求和即可，右侧绝对收敛也由下一节证明。

### 3.2 跟踪每一次非交换误差

暂略下标 $\lambda$。我们将 $\operatorname{tr}(UV)^n$ 换成 $\operatorname{tr}U^n V^n$，将 $D_1$ 中的 $(VU)^{n-1}$ 换成 $U^{n-1} V^{n-1}$，两者的目的都是恢复两谱基的标量式。关键是**第一种误差有两份交换子**。

对两个有界自伴阵 $U,V$，相邻交换逐步排序，给
$$
 \begin{aligned}
 |\operatorname{tr}(UV)^n-\operatorname{tr}U^n V^n|&\le C_2^n\|[U,V]\|_2^2,\\
 \|(VU)^{n-1}-U^{n-1}V^{n-1}\|_2&\le C_2^n\|[U,V]\|_2 .
 \end{aligned}\tag{13}
$$
第二式直接由 $O(n^2)$ 次交换。第一式两个端点的迹实，故各步只需估计实部。移到迹首后一次误差为 $\operatorname{Re\,tr}[U,V]Z$，因交换子反自伴，等于 $\operatorname{tr}[U,V](Z-Z^*)/2$。再将字 $Z$ 翻转成 $Z^*$（即逆序）只需 $O(n^2)$ 次交换。两次结合 Hilbert–Schmidt Cauchy–Schwarz 给第一式，所有多项式因子都可收入固定底数的指数界。

有如下两项积分估计：
$$
 \begin{aligned}
 \int_0^\infty\lambda^{t-1}\|[U_\lambda,V_\lambda]\|_2^2\,d\lambda
                  &\lesssim\mathcal D ,\\
 \int_0^\infty\lambda^{t-1}
 \|P^{1/2} S_\lambda D T_\lambda Q^{1/2}\|_2^2\,d\lambda
                  &\lesssim\|D\|_*^2 .\tag{14}
 \end{aligned}
$$
第一式令 $u_\lambda(x)=x/(Ax+\lambda),\ v_\lambda(y)=y/(By+\lambda)$。因 $u_\lambda(P)$ 与 $v_\lambda(P)$ 对易，交换子范数不超过
$2\|u_\lambda(P)(v_\lambda(Q)-v_\lambda(P))\|_2$。在两谱基下看
$u_\lambda(x)^2(v_\lambda(y)-v_\lambda(x))^2$。写 $m=x+y>0$，在 $\lambda\le m$ 时它至多为 $C_3(x-y)^2/m^2$（若 $x,y$ 可比用导数，否则用有界性），$\lambda>m$ 时至多为 $C_3m^2(x-y)^2/\lambda^4$。故积分与对应重叠权配对后由 (3) 控制。第二式只需
$$
 \int_0^\infty\frac{\lambda^{t-1}\,d\lambda}
 {(Ax+\lambda)^2(By+\lambda)^2}\lesssim (x+y)^{t-4}.
 \tag{15}
$$
用 $m$ 缩放，两个因子至少一个有固定正下界，另一个至少是缩放后的变量，故在零端由 $t>2$，无穷端由 $t<4$ 可积。再乘 $xy$ 即得。双零项皆置零。

因此在 (12) 的右端按所述方式交换，基点项误差 $\lesssim k^2\mathcal D$，一次项误差 $\lesssim k^2\sqrt{\mathcal D}\|C-C_0\|_*$（用积分 Cauchy–Schwarz）；均由 (7) 控制于 $O(k^2\mathcal E)$。此处取 $k^2 C_2<1/2$ 即可对所有 $n$ 求和。

### 3.3 标量零阶、一次项的精确抵消

写
$$
 r(x,y)=d_t\sum_{n\ge2}\frac{k^{2n-2}}n
         \int_0^\infty\lambda^{t-1}[u_\lambda(x)v_\lambda(y)]^n\,d\lambda ,
 \qquad
 r_1(x,y)=d_t\sum_{n\ge2} k^{2n-2}
         \int_0^\infty\lambda^{t-1}
             \frac{[u_\lambda(x)v_\lambda(y)]^n}{\sqrt{xy}}\,d\lambda.
$$
单零时 $r_1=0$。交换后的基点项为 $\sum r(x,y)|I_{xy}|^2$，一次项中的 $D_1$ 矩阵元为 $r_1(x,y)I_{xy}$。由 (15) 对前两份因子积分、其余用有界性，
$$
 |r(x,y)|\lesssim k^2(xy)^2(x+y)^{t-4},\quad
 |r_1(x,y)|\lesssim k^2(xy)^{3/2}(x+y)^{t-4}.
$$
也可在 $x+y=1,\ 1/2\le x/y\le2$ 上逐项微分至二阶，导数一致为 $O(k^2)$：分母的相对导数有界，至多多出 $O(n^2)$ 因子。这也验证上述标量求和与切线配对的绝对收敛。

置 $\xi=(H-H_0)/H_0,\ a_1=(AU-H\omega_X)/t,\ b_1=(BV'-H\omega_Y)/t$，均为 $O(k^2)$。声称
$$
 \begin{aligned}
 |r(x,y)-\xi L(x,y)xy-a_1 x^t-b_1 y^t|
           &\lesssim k^2(x-y)^2(x+y)^{t-2},\\
 |r_1(x,y)-\xi L(x,y)\sqrt{xy}|
           &\lesssim k^2 |x-y|(x+y)^{t-2} .
 \end{aligned}\tag{16}
$$
由齐次性、上述紧区间导数界和其余区域的零阶界，只要核对第一行左侧括号在 $(1,1)$ 为零且梯度为零，第二行在那里为零。第一行括号就是取一维 $P=x,\ Q=y,\ C=\sqrt{xy}$ 时的 $H\Omega$，此时 $R=\operatorname{diag}(\sqrt x,\sqrt y)M\operatorname{diag}(\sqrt x,\sqrt y)$。在 $x=y=1$，$\operatorname{tr}M^t=A a^2+B d^2+2k^2 H$，代入 (4) 得零。沿 $x$ 的导数中，$\partial_x\operatorname{tr}R^t/t=(M^t)_{11}=A a^2+k^2 H$，而
$\partial_x[L(x,y)xy]_{(1,1)}=H_0(1+\omega_X)$，
也正好抵消；$y$ 同理。第二行在 $(1,1)$ 处只需注意 $r_1(1,1)$ 是标量 $\mathcal R$ 在 $P=Q=C=1$ 的 $C$ 导数的一半，即 $(M^{t-1})_{12}/k-H_0=H-H_0$。这证明 (16)。

在 (4) 的 $H\Omega$ 中，将 $-\xi\mathcal Q(C)$ 从 $C_0$ 展开，恰好有上述两种标量括号。第一行乘重叠权求和由 (3) 控制于 $O(k^2\mathcal D)$；第二行乘 $(C-C_0)_{xy}$ 和相应重叠系数作实配对，由加权 Cauchy–Schwarz 给
$O(k^2\sqrt{\mathcal D}\|C-C_0\|_*)$；剩下的纯二次项为 $-\xi\mathcal Q(C-C_0)=O(k^2\mathcal E)$。结合 (12)–(14)，即得 (10)。

## 4. 主槽误差的吸收

按组交换，略去列下标。写 $N=N_0 U'$，$N_0=(NN^*)^{1/2}$，$U'$ 酉；令 $M_j'=m_j b_Y(D_j)$，$\mathcal L_j=V_j'+M_j'$。有
$$
 |\operatorname{tr}\Delta_j^*(C^*N_j-Y^{q-1})|
                      \lesssim k^{1/t}\mathcal L_j .\tag{17}
$$
证明与 L08e §4 对应，这里给出每个非整数幂次。仍拆成
$$
 C^*N-Y^{q-1}=Q(N-Y)+(C^*-Q)(N_0-X)U'+(C^*-Q)XU'.
$$
首项与 $\Delta_j$ 的配对由 (8) 及 $b_Y$ 的 Gram 下界控制于 $O(m_j^{-1/2}\mathcal L_j)$。第二项用 Hölder 指数 $t,q,q$，以及 (9) 和 $F(N_0-X)\lesssim K_X(N)\lesssim V_j'/z_j$，得
$$
 O\big(k^{-(t-2)/t}(m_j z_j)^{-1/q}\mathcal L_j\big)
                                   =O(k^{1/t}\mathcal L_j).
$$
第三项用 $X=P^\nu P^{1/2}$。由 (7) 有 $\|P^\nu(C-Q)\|_2^2\lesssim\mathcal E$。由 (3)、(6)，
$$
 \|U'^*P U'-Q\|_t^t
 \lesssim\|P-N_0^{2/K}\|_t^t+\|U'^*N_0^{2/K} U'-Q\|_t^t
 \lesssim(1+1/z_j)V_j'.
$$
故由 Hölder
$$
 \begin{aligned}
 \|P^{1/2}U'\Delta_j^*\|_2^2
 &\le\operatorname{tr}Q\Delta_j^*\Delta_j+
      \|U'^*P U'-Q\|_t\,\|\Delta_j\|_q^2\\
 &\lesssim[m_j^{-1}+(1+1/z_j)^{1/t}m_j^{-2/q}]\mathcal L_j
                  \lesssim k^{(t-1)/t}\mathcal L_j ,
 \end{aligned}
$$
因为 $z_j^{-1/t}m_j^{-2/q}=(m_j z_j)^{-1/t}m_j^{-(t-2)/t}\lesssim k$。两个 Hilbert–Schmidt 界相乘给所需估计，$t\ge3$ 保证 $(t-1)/(2t)\ge1/t$。这就证明 (17)。

将 (17) 乘质量求和，使用 $\sum\rho_j V_j'\lesssim\mathcal E$ 及 $K_Y(D_j)\gtrsim b_Y(D_j)$。由 (5)、(10) 取小 $k$ 后得到
$$
         \Psi\gtrsim\mathcal E+\Psi_{\rm axis}+\sum_j\rho_j M_j'\ge0 .
$$
在最优 $R$ 处，取等迫 $X=Y$，全部活跃形状由 (8) 和各主槽及纯轴的余差等于共同形状。补零下的相容酉变换如 L08e；反向及支撑上的对偶也相同。定理得证。

**边界。** $q<8/3$ 时 $t>4$，(11) 的正级数不再由同一积分给出，L08f 的区间夹法也没有延拓至 $K>3$。没有得到与 $\delta\downarrow0$ 无关的余弦半径，亦未就一般余弦或全部带符号梯度提出结论。

