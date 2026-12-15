# L08k：充分短行的无条件支撑与全行比近正交上界

**定理 A。** 固定 $2<q<4$，记 $p=q/(q-1)$。存在 $\varepsilon_q>0$，使任意有限两行非负实表 $V$，只要非零两行的欧氏长度之比（短除以长）不超过 $\varepsilon_q$，就有
$$
 \boxed{\quad \|T\|_q^q\le\sum_I\Lambda_{ij}\|T_{ij}\|_q^q,\qquad
             \|W\|_p^p\ge\sum_I\Lambda_{ij}^{1-p}\|W_{ij}\|_p^p.\quad} \tag{1}
$$
这里 $J_q(V)=(VV^\top)^{q/2-1}V$，$I=\{(i,j):V_{ij}>0\}$，
$\Lambda_{ij}=J_q(V)_{ij}/V_{ij}^{q-1}>0$（在 $I$ 上）。$T,W$ 为任意相容有限复矩形块阵，$T$ 在 $I$ 外为零，$W$ 无此限制。若两行内积正，上界取等恰为补零及逐块行、列酉变换后的 $V\otimes S$。对定权表 $V$ **无需任何行夹角、列数、单列质量、逐槽相对大小或纯轴条件**，常数不含块维数及秩。只有一行时由逐行比较仍有 (1)。

**推论 B。** 固定 $2<q\le3$，存在仅依赖 $q$ 的 $\eta_q>0$，使两行余弦至多 $\eta_q$ 的任意非负表均有 (1)，取等说明同上。确实，短行用定理 A，其余直接用 [L08j](L08j-all-orthogonal.md) 取 $\delta=\min(\varepsilon_q,1)$。两结论取 $V=C_q(T)$ 都给原上界。定权对偶不能直接推出任意含负梯度的原下界。两行可比且余弦离开零时未据此解决全题。

证明要点：主行全部替成同一形状后，右输入只剩平行和正交两部分。先对正交的 **Gram** 取增量凹切，精确保留短行内部 Jensen 项，再将两行形状还原。若仅将正交余量以相对误差展开，在几乎平行时会失去抵消。定理 A 采用 [L08](L08-triangular-stability.md) §1–2 的通用形状估计，不依赖两列结论、二维迹嵌入或低指 Signed。经典证明，未 Lean，不作首创声明。

## 1. 记号和账本

写
$$
 \alpha=q-2,\quad\beta=\alpha/2,\quad s=q/2=1+\beta,\quad
 F(M)=\operatorname{tr}|M|^q .
$$
对正半定 $S$ 及任意同阶形状 $N$，记
$$
 \begin{aligned}
 b_S(N)&=F(N)-F(S)-q\operatorname{Re\,tr} S^{q-1}(N-S),\\
 \ell_S(H)&=\operatorname{tr}S^\alpha HH^*,\qquad
 \ell'_S(H)=\ell_S(H^*),\\
 k_S(N)&=b_S(N)-s\ell_S(N-S)
       =F(N)-F(S)-s\operatorname{tr}S^\alpha(NN^*-S^2).
 \end{aligned}
$$
$b_S$ 在非正基点也以减一阶项定义。由 L08 (5)、(7) 及沿线段积分，
$$
 b_S(N)\asymp F(N-S)+\ell_S(N-S)+\ell'_S(N-S),\qquad
 k_S(N)\ge0,\qquad k_S(N)\asymp b_S(N)\quad(N\succeq0). \tag{2}
$$
一般基点 $S$ 时两侧权分别改成 $|S^*|^\alpha,|S|^\alpha$。功用相同的改权估计为
$$
 \operatorname{tr}|S+D|^\alpha H^*H\lesssim
 \operatorname{tr}|S|^\alpha H^*H+\|D\|_q^\alpha\|H\|_q^2. \tag{3}
$$
确实 $|S+D|^2\preceq2|S|^2+2|D|^2$；对 $A,B\succeq0$，
$\|(A+B)^\beta-A^\beta\|_{s/\beta}\lesssim\|B\|_s^\beta$。
后者可直接由
$x^\beta=c_\beta\int_0^\infty \lambda^{\beta-1}x/(x+\lambda)\,d\lambda$
（$c_\beta$ 以 $x=1$ 归一）得到：正的 resolvent 差至多 $\lambda^{-1}I$ 及
$(A+\lambda I)^{-1}B(A+\lambda I)^{-1}$，取前 $l$ 个特征值和后积分
$\lambda^\beta\min(l/\lambda,\sum_{j\le l}\lambda_j(B)/\lambda^2)$，
知第 $l$ 特征值至多常数乘前 $l$ 个 $\lambda_j(B)$ 平均的 $\beta$ 次幂。
用 Hardy 的 $\ell_s$ 平均不等式即可；亦可将序列延为单位区间阶梯函数，在 $[l,l+1]$ 上其初段平均至少该离散平均的一半，再用
$\|\int_0^1 f(ux)\,du\|_{L_s(dx)}\le\|f\|_s\int_0^1u^{-1/s}du$。

经换行和齐次归一，取
$$
 V=\binom{a^\top}{m b^\top},\quad a,b\ge0,\quad
 \|a\|_2=\|b\|_2=1,\quad h=a^\top b,\quad r=\sqrt{1-h^2},\quad
 \xi=mh,\qquad 0<m\ll1.
$$
$h=0$ 时两行分属不交列，逐行由凸性 $\operatorname{tr}(\sum a_i^2 X_i X_i^*)^s\le\sum a_i^2 F(X_i)$ 即可。下设 $h>0$，允许 $h=1$。记
$$
 (VV^\top)^\beta=\begin{pmatrix}A&k\\ k&D\end{pmatrix},
 \qquad L=k/\xi,\quad g=k\xi,\quad D_*=D-(mr)^\alpha .
$$
两个标量谱值为 $\lambda_+=1+O(\xi^2)$、$\lambda_-=(mr)^2/\lambda_+$，前式来自
$(\lambda_+-1)(\lambda_+-m^2)=\xi^2$。由差商
$L=(\lambda_+^\beta-\lambda_-^\beta)/(\lambda_+-\lambda_-)$，
$$
 A=1+O(m^\alpha),\quad L=1+O(m^\alpha),\quad
 0<D\le m^\alpha,\qquad D_*=\xi^2(1+O(m^\alpha)). \tag{4}
$$
末式用 $D=\lambda_-^\beta+L(m^2-\lambda_-)$；$D$ 上界是标量谱 Jensen。所有在用权正。

补零至块同阶，用独立列右酉使各上槽形状 $X_i\succeq0$，再用下行单个左酉使 $Y\succeq0$：
$$
 T=\binom{\mathcal A}{m B},\quad \mathcal A=[a_iX_i],\quad B=[b_i Y_i],
 \quad S=\sum a_i^2 X_i,\quad \rho_i=a_i b_i/h,\qquad Y=\sum\rho_i Y_i.
$$
未用形状取 $S$。通常不能使所有 $Y_i$ 都正。以下向量与投影均省略张量恒等阵。令
$$
 U_i=X_i-S,\quad U=[a_iU_i],\quad Ua=0,\quad
 B_\perp=B-hY a^\top=ZO,\quad
 Z=(BB^*-h^2Y^2)^{1/2}\succeq0,\quad OO^*=I,\quad Oa=0 .
$$
这是在 $a^\perp$ 上的极分解，必要时先补一列零。设
$$
 \begin{aligned}
 E&=\sum a_i^2 b_S(X_i)=\sum a_i^2 F(X_i)-F(S),\\
 R_X&=\sum\rho_i b_S(X_i),\qquad R_Y=\sum\rho_i b_S(Y_i),\qquad
 R_b=\sum b_i^2 k_S(Y_i),\\
 P&=E+\xi^2(R_X+R_Y)+\xi^2 m^2 R_b .
 \end{aligned}\tag{5}
$$
$R_b$ 只度量左 Gram 偏差。$b_S(Y)\le R_Y$。另有
$$
 J_X=\sum a_i^2 F(X_i)-F(\mathcal A)\gtrsim E .
$$
事实上设 $S_0=(\sum a_i^2 X_i^2)^{1/2}$，则
$J_X=\sum a_i^2 k_{S_0}(X_i)\gtrsim\sum a_i^2 b_{S_0}(X_i)=E+b_{S_0}(S)$。
所有隐常数只依赖 $q$；$o(P)$ 表示绝对值至多 $\omega_q(m)P$ 且 $\omega_q(m)\to0$，包括 $P=0$。

## 2. 正交形状的预算，含 $r\to0$

以下两个估计将独立使用：
$$
 b_{rS}(Z)\lesssim R_b+R_Y,\qquad
 m^\alpha\operatorname{tr}|B_\perp|^\alpha U^*U=o(P). \tag{6}
$$

**第一个估计。** 令 $R=R_b+R_Y$，当 $a_i\ge b_i/2$ 时取 $N_i=Y_i$，其余取 $N_i=(Y_iY_i^*)^{1/2}$。由 (2) 得 $\sum b_i^2 b_S(N_i)\lesssim R$。置 $W_i=N_i-S,\ V_i=Y_i-S,\ V_0=Y-S$，则
$$
 \begin{aligned}
 Z^2-r^2 S^2&=S H^*+H S+J,\\
 H&=\sum b_i^2 W_i-h\sum a_i b_i V_i,\qquad
 J=\sum b_i^2 W_i W_i^*-h^2 V_0^2,\\
 \ell'_S(H)&\lesssim r^2 R,\qquad \|J\|_s\lesssim R^{2/q}.
 \end{aligned}
$$
确实，在第一组 $H$ 的系数为 $b_i(b_i-ha_i)$，且 $\sum(b_i-ha_i)^2=r^2$。第二组 $\sum b_i^2\le4r^2,\ \sum a_i b_i\le2r^2$；故两项分别作加权 Cauchy–Schwarz 即可。$J$ 的估计由 (2) 和 Jensen。

记 $K_0=k_{rS}(Z)$，$\Delta_\alpha=Z^\alpha-(rS)^\alpha$。由正反两向的一阶余差，
$$
 K_0\le s\operatorname{tr}\Delta_\alpha (Z^2-r^2 S^2),\qquad
 \|\Delta_\alpha\|_{s/\beta}^{s/\beta}\lesssim K_0 .
$$
第二式因为 $\operatorname{tr}X^{s/\beta}$ 在 $Z^\alpha$ 处向 $(rS)^\alpha$ 的一阶余差恰为 $K_0/\beta$，且 Schatten 指数 $s/\beta>2$ 的一阶余差控制差的同次幂：用中点 Clarkson 并在中点取起点切平面即可。中点 Clarkson 本身由平方恒等式、迹幂凸性和正阵迹幂超可加性得到；后者将列 $[\sqrt P;\sqrt Q]$ 的左 Gram 作对角分块 pinching 即得。
故 $J$ 项至多 $C K_0^{\alpha/q} R^{2/q}$。对 $H$ 项先设 $r>0$，用 $Z,rS$ 两谱基和
$$
 v^2(u^\alpha-v^\alpha)^2
 \lesssim v^\alpha\big(u^q-v^q-sv^\alpha(u^2-v^2)\big)\qquad(u,v\ge0)
$$
得 $|\operatorname{tr}\Delta_\alpha H S|\lesssim
 r^{\alpha/2-1}\sqrt{K_0\,\ell'_S(H)}\lesssim \sqrt{K_0 R}$。
标量式在 $u+v=1$ 上比较双零及端点即可。$r=0$ 时 $H=0$。从而 $K_0\lesssim R$，由 (2) 得首式。

**第二个估计。** 令 $V'=[b_iV_i],\ V'_\perp=V'-h V_0a^\top$，
$\mathcal L=\operatorname{col}(I_n\otimes S,V'_\perp)$，其中 $n$ 是列数。因
$B_\perp=(b-ha)^\top\otimes S+V'_\perp$，有
$B_\perp^*B_\perp\preceq2\mathcal L^*\mathcal L$。我们证明
$$
 \operatorname{tr}|\mathcal L|^\alpha U^*U
       \lesssim E+E^{2/q}(h^2 R_Y)^{\alpha/q}. \tag{7}
$$
设 $A_i=(S^2+U_i^*U_i)^{1/2}$，在 $0\le\operatorname{Re} z\le1$ 作
$$
 U(z)=[a_i U_i A_i^{\beta-z}],\qquad
 \mathcal F(z)=U(z)\mathcal L^*(\mathcal L\mathcal L^*)^{(z-1)/2}.
$$
所有复幂在核上取零。$\|\mathcal F(\beta)\|_2^2$ 是 (7) 左侧；实部为零时，末两因子合起来收缩，$\|U(z)\|_2^2=\sum a_i^2\|U_i A_i^\beta\|_2^2\lesssim E$，用 (3) 或其证明。
实部为一时，$I_n\otimes S$ 给相同界，因为 $\|A_i^{-1}S\|_\infty\le1$。令 $p_*=2q/\alpha$，有 $1/p_*+1/q=1/2$；从 $\|U_i A_i^{-1}\|_\infty\le1$ 与 $\|U_i A_i^\beta\|_2$ 作 Schatten 三线插值（比例 $\beta/(1+\beta)$），有
$\sum a_i^2\|U_i A_i^{\beta-1-i\tau}\|_{p_*}^{p_*}\lesssim E$。于是
$$
 \|U(1+i\tau)(V')^*\|_2
 \le\sum a_i b_i \|U_i A_i^{\beta-1-i\tau}\|_{p_*}\|V_i\|_q
 \lesssim E^{1/p_*}(h^2 R_Y)^{1/q}.
$$
这里序列 Hölder 用 $p_*,q,2$，最后权的平方和为
$\sum(a_i b_i)^{2/q}(b_i^2)^{1-2/q}\le h^{2/q}$。
$h V_0 a^\top$ 项用 $\|V_0\|_q^q\lesssim R_Y$ 和 $h\le h^{2/q}$ 同样成立。
对 $\|\mathcal F\|_2$ 用三线定理得到 (7)。由算子单调性及 (7)，(6) 第二式左侧至多
$$
 C m^\alpha E+C m^{\alpha-2\alpha/q}E^{2/q}(\xi^2 R_Y)^{\alpha/q}
   =o(P)
$$
因为 $\alpha-2\alpha/q=\alpha^2/q>0$。同一指数也给出后文常用的
$$
 \xi^2 m^\alpha\big[R_Y+(R_Y+R_b)^{\alpha/q}R_Y^{2/q}\big]=o(P). \tag{8}
$$

## 3. 两个 Gram 切平面与形状一阶项

对固定 $Q\succeq0$，函数
$$
 P'\longmapsto\operatorname{tr}(P'+Q)^s-\operatorname{tr}(P')^s
$$
在正锥上凹。事实上迹 $s$ 次幂在正定点 $M$ 沿自伴 $H$ 的 Hessian 为
$s c_\beta\int\lambda^\beta\operatorname{tr}R H R H\,d\lambda,\ R=(M+\lambda I)^{-1}$。
此二次型随 $M$ 增大而减小，因为两个 $R$ 可逐个增减（$H R H\succeq0$）。边界加 $\epsilon I$ 再取极限，切平面仍可用。

置
$$
 T_u=\binom{S a^\top}{\xi Y_u a^\top+m ZO},\qquad
 Y_u=S+u(Y-S),\quad 0\le u\le1,\qquad
 H_1=\binom U0,\quad K_1=\binom0{\xi(Y-S)a^\top}.
$$
$T=T_1+H_1$，$T_1$ 的下行正是 $mB$。对右 Gram，固定 $Q=m^2B^*B$，将上行 Gram 在 $a S^2 a^\top$ 处取上述切平面，得
$$
 F(T)\le F(T_1)+F(\mathcal A)-F(S)+DF_{T_1}[H_1]
                  +s\operatorname{tr}(T_1^*T_1)^\beta U^*U .
$$
这里 $Ua=0$ 消去仅上行切平面的全部项。末项把 $(T_1^*T_1)^\beta$ 压至 $a^\perp$，由算子凹性不超过 $m^\alpha |B_\perp|^\alpha$（作为该子空间的算子），故由 (6) 为 $o(P)$。

再对 $T_0$ 的左 Gram，固定第一块列 $[S;\xi S]$ 的左 Gram，将另一项 $\operatorname{diag}(0,m^2 Z^2)$ 在 $\operatorname{diag}(0,m^2r^2 S^2)$ 处取切平面。因 $Oa=0,\ OO^*=I$，正得到
$$
 F(T_0)\le F(V)F(S)+m^q[F(Z)-F(rS)]
               +s m^2 D_*\operatorname{tr}S^\alpha(Z^2-r^2S^2). \tag{9}
$$
保留此处的 $D_*$ 而非近似它是处理 $r\to0$ 的关键。

下面证明
$$
 F(T)\le F(T_0)+F(\mathcal A)-F(S)+DF_{T_0}[H_1+K_1]
                             +s\xi^2\ell_S(Y-S)+o(P). \tag{10}
$$
在 $T_u$ 处用右 Gram 的 Hessian 公式。第一部分为
$q\operatorname{Re\,tr}(T_u^*T_u)^\beta H^*K$。
余下部分是半正定二次型，其对角值至多
$C\operatorname{tr}(T_uT_u^*)^\beta H H^*$。
确实沿 $H$ 的 Gram 导数为 $T_u^*H+H^*T_u$；在奇异基中积分时，每个 $|H_{ij}|^2$ 的系数由
$$
 C\int_0^\infty\frac{\lambda^\beta\sigma_i^2}
          {(\sigma_i^2+\lambda)(\sigma_j^2+\lambda)}\,d\lambda
 \lesssim\sigma_i^\alpha
$$
控制。可对 $\operatorname{tr}(T_u^*T_u+\epsilon I)^s$ 先用积分式，第二部分的同一上界与 $\epsilon$ 无关，第一部分和梯度连续取极限。

余下部分在 $H_1$ 处由行压缩至多 $C\ell_S(U)\lesssim E$，在 $K_1$ 处至多
$$
 C\xi^2\operatorname{tr}(\xi^2Y_u^2+m^2Z^2)^\beta(Y-S)^2=o(P).
$$
后者把 $[hY_u,\ Z]$ 在 $[hS,\ rS]$ 处用 (3)，再用 (2)、(6) 首式和 (8)。故混合余项亦为 $o(P)$。第一部分的混合项为零，因 $H_1^* K_1=0$。其 $K_1$ 对角项在压至 $a$ 后用
$$
 S^\alpha\preceq a^\top(T_u^*T_u)^\beta a
      \preceq (S^2+\xi^2Y_u^2)^\beta
$$
夹住。左侧由算子单调，右侧由压缩凹性。上端再以
$Y_u^2\preceq2S^2+2(Y-S)^2$ 和 (3) 证明中的幂差估计，可知该对角项等于
$q\xi^2\ell_S(Y-S)+O(\xi^{2+\alpha}R_Y)$。故
$DF_{T_1}[H_1]=DF_{T_0}[H_1]+o(P)$，且 $F(T_1)$ 沿 $K_1$ 的二阶积分主项恰为 $s\xi^2\ell_S(Y-S)$，得到 (10)。

## 4. 梯度对正交形状的依赖

我们要证明
$$
 \begin{aligned}
 DF_{T_0}[H_1]&=qg\sum\rho_i\operatorname{Re\,tr}S^\alpha U_iY_i^*+o(P),\\
 DF_{T_0}[K_1]&=q\xi^2(L+D)\operatorname{Re\,tr}S^{q-1}(Y-S)+o(P).
 \end{aligned}\tag{11}
$$
写 $D_Z=\xi^{-1}[(T_0T_0^*)^\beta]_{12}$，$N_Z=[(T_0T_0^*)^\beta]_{22}$。在 $Z_0=rS$，
$D_{Z_0}=L S^\alpha,\ N_{Z_0}=D S^\alpha$。真实梯度两项分别为
$$
 q\xi m\operatorname{Re\,tr} D_Z^* H_0 Z,\qquad
 q\xi^2\operatorname{Re\,tr}(Y-S)^*(D_Z^*+N_Z)S,\qquad H_0=UO^* .
$$
因 $Ua=0$，$H_0 Z=UB^*$。故两式只需将左侧两个系数替换为 $Z_0$ 处的取值，**不**替换 $H_0Z$ 中的 $Z$。

记 $\lambda=m^2\mu,\ L_\lambda=S^2/(S^2+\lambda I)$，
$R_W=(W^2+\mu(I+\xi^2 L_\lambda))^{-1}$。左 Gram 为
$\left(\begin{smallmatrix}S^2&\xi S^2\\ \xi S^2&\xi^2 S^2+m^2 Z^2\end{smallmatrix}\right)$。
Schur 取逆和分数幂积分给出
$$
 \begin{aligned}
 D_Z-D_{Z_0}&=c_\beta m^\alpha\int_0^\infty
           \mu^\beta L_\lambda (R_Z-R_{Z_0})\,d\mu,\\
 (D_Z^*+N_Z)-(D_{Z_0}^*+N_{Z_0})&=c_\beta m^\alpha\int_0^\infty
          \mu^\beta(R_{Z_0}-R_Z)(I-L_\lambda)\,d\mu .
 \end{aligned}\tag{12}
$$
第二行必须合并后再估计。置 $\Delta=Z-Z_0$。两行 Cauchy–Schwarz 共用
$$
 \int_0^\infty \mu^\beta
     \|R_{Z_0}^{1/2}(Z_0\Delta+\Delta Z)R_Z^{1/2}\|_2^2\,d\mu
        \lesssim b_{Z_0}(Z)\lesssim R_b+R_Y .
$$
确实 $Z_0\Delta+\Delta Z=Z^2-Z_0^2$，两侧 $R_W$ 可各自放大至 $(W^2+\mu I)^{-1}$，两谱基积分同 §3，得到 $\ell_{Z_0}(\Delta)+\ell'_Z(\Delta)$ 的常数倍上界，再用 (2)、(3)、(6)。

第一行配对 $H_0 Z$ 的另一因子平方为
$$
 \int_0^\infty\mu^\beta
   \|R_{Z_0}^{1/2}L_\lambda H_0 Z R_Z^{1/2}\|_2^2d\mu
          \lesssim\ell'_Z(H_0)
          =\operatorname{tr}|B_\perp|^\alpha U^*U,
$$
其中 $L_\lambda$ 与 $R_{Z_0}$ 交换。因此总误差至多
$C\xi m\,m^\alpha\sqrt{(R_b+R_Y)\ell'_Z(H_0)}=o(P)$，用 (5)、(6)。
第二行配对的另一因子平方为
$$
 \begin{aligned}
 &\int_0^\infty\mu^\beta\|R_Z^{1/2}(Y-S)S(I-L_\lambda)
                                         R_{Z_0}^{1/2}\|_2^2d\mu\\
 &\qquad\le\int_0^\infty\mu^{\beta-2}
          \operatorname{tr}(Y-S)^2 S^2
                  \frac{m^4\mu^2}{(S^2+m^2\mu I)^2}\,d\mu
         \lesssim m^{2-\alpha}\ell_S(Y-S).
 \end{aligned}
$$
最后在 $S$ 的谱上换元，零谱项为零。所以误差至多
$C\xi^2 m^{1+\alpha/2}\sqrt{(R_b+R_Y)R_Y}=o(P)$。这证明 (11)，没有在 $r$ 或最小正谱值上作除法估计。

## 5. 短行的 Jensen 余差

还需说明
$$
 m^q\big[r^\alpha R_b-k_{rS}(Z)\big]\ge-o(P). \tag{13}
$$
若 $r=0$ 则 $a=b$，$Z^2=\sum b_i^2(Y_i-Y)(Y_i-Y)^*$，故
$k_0(Z)=F(Z)\le\sum b_i^2 F(Y_i-Y)\lesssim R_Y$，已足够。下设 $r>0$。由 Gram 恒等式，
$$
 r^\alpha R_b-k_{rS}(Z)=r^\alpha(\mathcal J+h^2 k_S(Y)),\qquad
 \mathcal J=\sum b_i^2 F(Y_i)-h^2 F(Y)-r^2 F(Z/r).
$$
$\mathcal J$ 不假设非负。取 $G(N)=k_{Z/r}(N)$，则
$\mathcal J=\sum b_i^2 G(Y_i)-h^2 G(Y)$。

对任意 $C\succeq0$，$G_C(N)=k_C(N)$ 满足
$$
 \big(\sqrt{G_C(N)}-\sqrt{G_C(Y)}\big)^2
          \lesssim b_Y(N)+\ell_C(N-Y). \tag{14}
$$
事实上 $DG_C|_X[H]=q\operatorname{Re\,tr}((XX^*)^\beta-C^\alpha)X H^*$。用 $C$ 的左谱基和 $X$ 的右奇异基，因
$$
 u^2(u^\alpha-v^\alpha)^2
       \lesssim (u^\alpha+v^\alpha)\big(u^q-v^q-sv^\alpha(u^2-v^2)\big),
$$
得到 $|DG_C|_X[H]|\lesssim\sqrt{G_C(X)}
(\ell_C(H)+\operatorname{tr}|X|^\alpha H^*H)^{1/2}$。
这里 $u,v$ 分别是 $X$ 的奇异值和 $C$ 的谱值，$G_C(X)$ 按左奇异向量与 $C$ 谱向量的重叠模方展开。沿 $Y$ 到 $N$ 对 $\sqrt{G_C+\epsilon}$ 积分，用 (2)、(3) 再令 $\epsilon\downarrow0$，即得 (14)。

现在对 $\theta\ge0$ 用
$G(N)+\theta^2 G(Y)\ge2\theta\sqrt{G(N)G(Y)}$ 及 (14)，且
$G(N)-G(Y)-DG|_Y[N-Y]=b_Y(N)-s\ell_{Z/r}(N-Y)$，得
$$
 G(N)\ge(2\theta-\theta^2)G(Y)+\theta DG|_Y[N-Y]
                  -C_q\theta\big[b_Y(N)+\ell_{Z/r}(N-Y)\big].
$$
在 $b_i>0$ 上取 $\theta_i=ha_i/b_i$，按 $b_i^2$ 加权。一次项恰消，
$\sum b_i^2(2\theta_i-\theta_i^2)\ge h^2$。从而
$$
 r^\alpha\mathcal J\ge-C_q h^2\sum\rho_i
                    [b_Y(Y_i)+\ell_Z(Y_i-Y)].
$$
由 $\sum\rho_i b_Y(Y_i)=R_Y-b_S(Y)$、(2)、(3) 在 $rS$ 处改权及 (6) 首式，右端绝对值至多
$C_q h^2[R_Y+(R_b+R_Y)^{\alpha/q}R_Y^{2/q}]$，其中
$\sum\rho_i\ell_S(Y_i-Y)\le\sum\rho_i\ell_S(Y_i-S)$。
乘 $m^q$ 用 (8)，便得 (13)。此步骤不要求 $a_i/b_i$ 有界。

## 6. 记账及取等

(1) 上界右端为
$$
 A\sum a_i^2 F(X_i)+Dm^2\sum b_i^2 F(Y_i)
                    +g\sum\rho_i[F(X_i)+F(Y_i)] .
$$
$F(V)=A+Dm^2+2g$。为明确 (9) 与 (13) 的抵消，短行部分有精确恒等式
$$
 \begin{aligned}
 &Dm^2\Big(\sum b_i^2 F(Y_i)-F(S)\Big)-m^q[F(Z)-F(rS)]
               -s m^2 D_*\operatorname{tr} S^\alpha(Z^2-r^2 S^2)\\
 &\qquad=m^2D_* R_b+m^q[r^\alpha R_b-k_{rS}(Z)]
               +sD\xi^2\operatorname{tr} S^\alpha(Y^2-S^2).
 \end{aligned}
$$
记 $\Psi$ 为上界右端减 $F(T)$。代入 (9)–(11)、(13)。主行留下 $J_X+(A-1)E$。短行末项的一阶部分与 (11) 第二行的 $D$ 项相消，二阶部分非负；其余一次项由 $g$ 权两列消去。因 $g=\xi^2(1+O(m^\alpha))$ 且 $\ell_S(Y-S)\lesssim R_Y$，得到
$$
 \begin{aligned}
 \Psi&\ge J_X+m^2D_* R_b+g\,\mathcal B-o(P),\\
 \mathcal B&=\sum\rho_i\left[b_S(X_i)+b_S(Y_i)
             -q\operatorname{Re\,tr} S^\alpha U_i(Y_i-S)^*\right]
                                  -s\ell_S(Y-S)\\
 &=\sum\rho_i\big[k_S(X_i)+k_S(Y_i)+s\ell_S(X_i-Y_i)\big]
                                  -s\ell_S(Y-S).
 \end{aligned}\tag{15}
$$
令 $\bar U=\sum\rho_i U_i,\ V_0'=\sum\rho_i\ell_S(X_i-Y_i-(S+\bar U-Y))$。方差分离后，最后一行均值差的代价乘 $g$ 至多
$$
 2sg\sqrt{\ell_S(\bar U)\ell_S(Y-S)}
   \lesssim m\sqrt{E\,\xi^2 R_Y}=o(P),
$$
因 $\ell_S(\bar U)\le h^{-2}\sum a_i^2\ell_S(U_i)\lesssim h^{-2}E$。
其余正项控制 $R_X+R_Y$：首先 $\sum\rho_i k_S(X_i)\gtrsim R_X$；
其次
$$
 \begin{aligned}
 \sum\rho_i\ell_S(Y_i-Y)&\le2V_0'+2\sum\rho_i\ell_S(X_i-S),\\
 k_S(Y)&\le\sum\rho_i k_S(Y_i)+s\sum\rho_i\ell_S(Y_i-Y)
 \end{aligned}
$$
由平方三角及 $b_S$ 凸性。又 $Y\succeq0$ 给 $\ell_S(Y-S)\lesssim k_S(Y)$，而
$R_Y=\sum\rho_i k_S(Y_i)+s\ell_S(Y-S)+s\sum\rho_i\ell_S(Y_i-Y)$。故由 (4)、(5)、(15)，对充分小的 $m$ 有
$$
                            \Psi\gtrsim P.
$$
若取等，所有活动上槽和全部混合列下槽的形状均为 $S$。纯下槽则由 $R_b=0$ 得 $Y_iY_i^*=S^2$，可用各自列右酉化为 $S$。反向取等直接代入。对任意 $W$ 将 $T$ 限在 $I$，用 Schatten 对偶及各槽的加权 $\ell_q$ 对偶即得 (1) 第二式。定理 A 与推论 B 证毕。

