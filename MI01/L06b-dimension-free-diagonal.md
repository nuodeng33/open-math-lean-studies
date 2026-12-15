# L06b：无维数、无谱隙的两列近对角扇区

**定理。** 固定 $2<q\le3,\ 0<\delta\le1$。设 $A,B,C,D$ 为任意有限相容复矩形块，写
$$
 T(t)=\begin{pmatrix} A&tC\\tB&D\end{pmatrix},\qquad
 V(t)=\begin{pmatrix} a&tc\\tb&d\end{pmatrix},\qquad
 \Delta(t)=\|V(t)\|_q^q-\|T(t)\|_q^q,
$$
其中 $a,b,c,d$ 是对应块的 Schatten $q$ 范数。若 $\delta\le a,d\le1,\ \max(b,c)=1$，则存在**只依赖 $q,\delta$** 的 $C_*>0,\ t_*>0$，对所有 $|t|\le t_*$，
$$
 \boxed{\quad
 \left|\Delta(t)-\tfrac12t^2\Delta''(0)\right|
 \le C_* |t|^q \Delta''(0).
 \quad} \tag{1}
$$
所以适当减小 $t_*$ 即得 $\Delta(t)\ge t^2\Delta''(0)/4\ge0$。非零 $t$ 取等仅限 [L06](L06-diagonal-hessian.md) 的共同张量形状。这里**不限制各块的秩、最小非零奇异值、奇异向量、维数或两条交叉方向的相对大小**。由齐次性，这给出只取决于对角块范数比的两列上界邻域。第 6 节给共轭下界推论。

这是 [L06a](L06a-uniform-invertible-diagonal.md) 的加强，证明不调用其有界逆 Taylor 论证。假设对角两槽都不小仍是限制，$t_*$ 也没有被证明可取到覆盖全部表。经典证明，未 Lean，不主张首创。

## 1. 分解和全局二阶亏量

补零并用行列酉变换，必要时交换两行和两列，设 $b=1,\ 0\le c\le1$，
$$
 A=aX,\quad B=Y,\quad C=cN,\quad D=dZ,\qquad
 X,Y,Z\succeq0,\quad \|X\|_q=\|Y\|_q=\|Z\|_q=\|N\|_q=1 .
$$
先使 $A,D$ 半正定，再在第二行、第二列用一对互逆的酉变换使 $B$ 半正定，极分解均可补成酉阵。$c=0$ 时 $N$ 任取。记
$$
 F(W)=\operatorname{tr}|W|^q,\quad
 \mathcal D=\Delta''(0)/q,\quad r=1-2/q,\quad \beta=q/2-1,\qquad
 P=X^q,\ R=Z^q,\ S=Y^q .
$$
以下 $\lesssim$ 的常数只依赖 $q,\delta$。本节重述并齐次化 L06a 的差商亏量，不能把那里的正紧谱区间常数直接用到奇异情形。

取 $P,R$ 的谱基，特征值分别为 $u_i,v_j$。矩阵分量 $N_{ij},Y_{ij}$ 对应输出用 $P$ 的基、输入用 $R$ 的基。沿用 L06 的 $L,K,E$，置
$$
 L_0=L(a,d),\quad K_0=K(a,d),\quad
 H_1=L_0+K_0/c,\qquad H_2=L_0+cK_0.
$$
先用 $c>0$，零时取下述乘积的连续极限。记 $\phi(u,v)=\Phi(a^qu,d^qv)$，$\Phi$ 如 L06 式 (3)，用 $G^2=\operatorname{diag}(1/H_1,1/H_2)$。在 $(1,1)$ 的切平面写 $w(u,v)=\theta u+(1-\theta)v$。定义
$$
 \mathcal M(u,v)=w^r\operatorname{diag}(H_1,H_2)-E(a u^{1/q},d v^{1/q}),
 \qquad I_W=1-\sum_{ij}w(u_i,v_j)^r|W_{ij}|^2 .
$$
由 L06，$\mathcal M\succeq0$，$I_N,I_Y\ge0$，且
$$
 \mathcal D=\sum_{ij}z_{ij}^*\mathcal M(u_i,v_j)z_{ij}+c^2H_1 I_N+H_2 I_Y,\qquad
 z_{ij}=(cN_{ij},Y_{ij})^t .\tag{2}
$$

对 $u+v>0$，写 $m=u+v,\ \xi=(u-v)/m$，有
$$
\begin{aligned}
 &\theta,\ 1-\theta\gtrsim1,\qquad
 \mathcal M(u,v)\succeq c_0\,m^r \xi^2\operatorname{diag}(H_1,H_2),\\
 &\lambda=c\mathcal M_{11}\gtrsim m^r,\qquad
 |K(a u^{1/q},d v^{1/q})/\lambda-1|\lesssim|\xi| .
\end{aligned} \tag{3}
$$
其中 $c_0>0$ 与 $c$ 无关。证明：由齐次性只需在 $u+v=1$ 上讨论。$a,d,c$ 所在范围紧。$c=0$ 时 $1/H_1$ 延拓为零，$\phi$ 延拓为 $L$ 的归一化 $1/r$ 次幂；在 $(1,1)$ 附近连同二阶导连续，因最大特征值简单正。两条轴上函数值都严格正，故切平面系数一致正。由 L06 §2 的严格凹性，$w^r-\phi^r$ 在 $u\ne v$ 处严格正，含端点；在 $u=v$ 附近用固定 $v$ 沿 $u$ 的二阶 Taylor 余项，$\partial_u^2\phi<0$ 对各参数均成立（双曲参数 $x=0$ 时式 (4) 第一行仍严格正）。于是 $w^r-\phi^r\gtrsim\xi^2$，给出矩阵下界。$c\mathcal M_{11}$ 在 $c=0$ 延拓为 $K_0 w^r$，其余在 $u\ne v$ 由矩阵下界严格正、在 $u=v$ 恰等于 $K_0 u^r$。最后的比值在对角点等于一、附近一阶导一致有界，其余由紧性即得。若 $u=v=0$，所有含 $m^r$ 的项记为零，无需定义比值。

由 (2)、(3)、$H_2\asymp1,\ c^2H_1\asymp c$，
$$
 \sum m^r\xi^2\big(|Y_{ij}|^2+c|N_{ij}|^2\big)+I_Y+c I_N\lesssim\mathcal D.
$$
此后求和中 $m,\xi,w$ 按 $(u_i,v_j)$ 取。因 $|w^r-\theta u^r-(1-\theta)v^r|\lesssim m^r\xi^2$（同样归一到 $m=1$），用 Hölder 使各项非负，有
$$
 \begin{aligned}
 &(1-\operatorname{tr}P^rY^2)+(1-\operatorname{tr}R^rY^2)\\
 &\qquad+c(1-\operatorname{tr}P^rNN^*)+c(1-\operatorname{tr}R^rN^*N)\lesssim\mathcal D .
 \end{aligned} \tag{4}
$$
又配方给出
$z_{ij}^*\mathcal M z_{ij}\ge c\lambda |N_{ij}-(K/\lambda)Y_{ij}|^2$
（$K$ 在对应的谱对取值）。由 (3) 得
$$
 c\sum m^r|N_{ij}-Y_{ij}|^2\lesssim\mathcal D . \tag{5}
$$
当 $c=0$，所有应丢弃的 $N$ 项都已带 $c$，(2)–(5) 用剩余项成立。

## 2. 转为形状距离和带权二次量

对 $U\succeq0$ 记
$$
 e_U(H)=\operatorname{tr}U^{q-2}(HH^*+H^*H).
$$
对 $H_1'=X-Y,\ H_2'=Z-Y,\ H_3'=N-Y$ 分别配重 $\omega_1=\omega_2=1,\ \omega_3=c$。目标是
$$
 \omega_i\left(\|H_i'\|_q^q+e_Y(H_i')+
 \big|\operatorname{Re\,tr}Y^{q-1}H_i'\big|\right)\lesssim\mathcal D .\tag{6}
$$

先论 $i=1,2$。在 $P,S$ 各自的谱基展开 (4) 第一项，按基向量内积模平方求和，对每对谱值 $u,s$ 的标量亏量为
$$
 d_r(u,s)=r u+(1-r)s-u^r s^{1-r}.
$$
在 $u+s=1$ 的紧线段上，$d_r$ 控制 $d_{1/q}(u,s)$ 和 $s^r(u^{1/q}-s^{1/q})^2$ 各自的常数倍：前者在非对角点严格正，在对角点二阶消失，后两项均至少二阶消失。再由齐次性得到
$$
 1-\operatorname{tr}Y^{q-1}X+e_Y(X-Y)\lesssim\mathcal D .
$$
对 $Z$ 同理。对任意两单位 $q$ 范数阵 $U,V$ 有
$$
 \|(U-V)/2\|_q^q\le1-\|(U+V)/2\|_q^q . \tag{7}
$$
这是 Clarkson 不等式：将 $(U\pm V)/2$ 的两个右 Gram 相加，先用正阵迹幂 $q/2$ 的超可加性，再用凸性。此处超可加性也可沿一条正方向积分，因 $x^\beta$ 算子单调。用 $Y^{q-1}$ 作 $(X+Y)/2$ 的对偶测试，再用 (7)，即得 (6) 前两种情形。

对 $i=3$，(4)、(5) 和极化恒等式给出
$$
 c\big(1-\operatorname{tr}P^r[(N+Y)/2][(N+Y)/2]^*\big)\lesssim\mathcal D .
$$
括号中被减项不超过 $\|(N+Y)/2\|_q^2$，用 (7) 得 $c\|N-Y\|_q^q\lesssim\mathcal D$。注意这一步没有通过有界逆从二次量推出 $q$ 次量。

还需改变二次量的权。先列出两个事实：
$$
\begin{aligned}
 |F(A+H)-F(A)-DF_A[H]-\tfrac12D^2F_A[H,H]|&\lesssim\|H\|_q^q,\\
 D^2F_U[H,H]&\asymp e_U(H)\qquad(U\succeq0).
\end{aligned}\tag{8}
$$
第一条引用 [Heinävaara, *Tracial joint spectral measures*, Corollary 1.5](https://arxiv.org/html/2310.03227v1)，将两矩阵的实线性跨度等距嵌入实 $L_q$（亦见该文 Theorem 1.4 对 Hermitian dilation 的积分式）。实标量 $|x|^q$ 的二阶导为 $(q-2)$-Hölder，故逐点 Taylor 后积分即可；各次项可积由 Hölder，系数由沿直线的导数唯一确定。第二条在正定谱基直接微分：令 $x_i$ 为 $U$ 谱值，
$$
 \frac1qD^2F_U[H,H]=\operatorname{tr}U^{q-2}H^*H+
 \frac12\sum_{ij}\frac{x_i^{q-2}-x_j^{q-2}}{x_i^2-x_j^2}
 |x_iH_{ij}+x_j\overline{H_{ji}}|^2 .
$$
下界取首项并另用伴随式；上界利用差商至多 $\max(x_i,x_j)^{q-4}$。奇异时由连续性延拓整个二阶式。

由 (8) 还得
$$
 |D^2F_{A_1}[H,H]-D^2F_{A_2}[H,H]|
 \lesssim \|A_1-A_2\|_q^q+\|H\|_q^q .\tag{9}
$$
只需将 $F(A_1+H)+F(A_1-H)-2F(A_1)$ 分别在 $A_1,A_2$ 展开；在 $A_2$ 展开时常数、一次及纯 $A_1-A_2$、混合的二次项均消去。对 $A_1=\operatorname{diag}(X,Z),\ A_2=\operatorname{diag}(Y,Y)$ 及只有右上块为 $N-Y$ 的 $H$ 应用此式，乘 $c$，由 (5) 和 (8) 得 $c\,e_Y(N-Y)\lesssim\mathcal D$。再在 $Y$ 将 $F(N)=F(Y)$ 用 (8) 展开即得 (6) 最后一项。

以后记 $X_u=Y+u(X-Y),\ Z_u=Y+u(Z-Y)$，$0\le u\le1$。再次用 (8)、(9)，对任意 $H$ 属于 $X-Y,Z-Y,c(N-Y)$ 的有界标量线性组合，都有
$$
 \|H\|_q^q+e_{X_u}(H)+e_{Z_u}(H)+|\operatorname{Re\,tr}Y^{q-1}H|\lesssim\mathcal D . \tag{10}
$$
末项的系数须为实数，以下只用实数；前三项允许复系数。

## 3. 只在相对伸缩中求高阶导，不要求原矩阵可逆

以下 $L(t)=V(t)\otimes I$，$b=1$。取 $|t|\le\delta/2$，则 $L(t)^*L(t)$ 与恒等阵一致可比。令 $J=\operatorname{diag}(X_u,Z_u)$。设 $H(t),K(t)$ 为仿射矩阵路径，每个块的常数项及线性项均是 (10) 中的有界实线性组合，系数界只依赖 $q,\delta$。则
$$
 \left|\frac{d^k}{dt^k}D^2F_{L(t)J}[H(t),K(t)]\right|
 \lesssim \mathcal D,\qquad 0\le k\le4. \tag{11}
$$
这里不对 $F$ 本身主张全空间 $C^6$。关键是 $t$ 仅作用在 $J$ 的左侧，零奇异值不随 $t$ 开裂。

由实极化只需证 $K(t)=H(t)$。以下略去 $t$，写
$$
 Q=JL^*LJ,\quad R_\lambda=(Q+\lambda I)^{-1},\quad
 S_\lambda=(J^2+\lambda I)^{-1},\quad U_\lambda=J^2 S_\lambda,\quad
 E=J L^*H+H^*LJ .
$$
令 $k_\beta=\sin(\pi\beta)/\pi$。二阶迹幂式为
$$
 \frac{D^2F_{LJ}[H,H]}q
 =\operatorname{tr}Q^\beta H^*H+
 \frac{k_\beta}{2}\int_0^\infty\lambda^\beta
 \operatorname{tr}R_\lambda E R_\lambda E\,d\lambda .\tag{12}
$$
它由 $Q^\beta=k_\beta\int_0^\infty\lambda^{\beta-1}(I-\lambda R_\lambda)\,d\lambda$ 的微分得出。对奇异的 $Q$，先把 $Q$ 换作 $Q+\varepsilon I$ 微分 $\operatorname{tr}(Q+\varepsilon I)^{q/2}$；在 $LJ$ 的奇异基中，两个零奇异值所对应的 $E$ 分量必为零，其余差商有有限极限。与 (8) 对 $LJ$ 作奇异分解的连续二阶式相符，积分以正项单调极限或下列界处理。因此 (12) 适用于任意 $J\succeq0$。

暂记 $R=R_\lambda,S_0=S_\lambda,U=U_\lambda$。有 $R\lesssim S_0,\ JRJ\lesssim I$（此处为 Loewner 序）。求导逆阵，每个 $R^{(k)}$ 在 $k>0$ 时是下列形式的有限和：
$$
 R J M_1 J R\cdots J M_l J R ,
$$
各 $M_i$ 为 $L^*L$ 的一阶或二阶导，算子范数一致有界。于是
$$
 \|S_0^{-1/2} R^{(k)} S_0^{-1/2}\|_\infty\lesssim1,\qquad
 -C U\preceq (I-\lambda R)^{(k)}\preceq C U
 \quad (0\le k\le4). \tag{13}
$$
第一式由 $R\lesssim S_0,\ JS_0J\preceq I$。第二式在 $k=0$ 时由 $Q\lesssim J^2$ 及 $x/(x+\lambda)$ 的算子单调性。对 $k>0$，用 resolvent 恒等式
$$
 JR=[I-JRJ(L^*L-I)]J S_0,\qquad
 \sqrt{\lambda}\|JR x\|\lesssim\sqrt{\lambda}\|J S_0 x\|
 \le\|U^{1/2}x\|.
$$
将两端的 $JR$ 各配 $\sqrt\lambda$，中间的 $JRJ$ 有界，给出 (13)。

现在对 (12) 首项的积分求导，(13) 将其控制在有限个如下非负量的常数倍之和内：
$$
 \int_0^\infty\lambda^{\beta-1}\operatorname{tr}U_\lambda H_i^* H_i\,d\lambda
 =k_\beta^{-1}\operatorname{tr}J^{2\beta}H_i^*H_i\lesssim\mathcal D ,
$$
其中 $H_i$ 为 $H$ 的常数项、线性项，用了 (10) 和 $2\beta=q-2$。混合项用 Cauchy–Schwarz。对第二项，任意 $E$ 的导数由 $J L_i^* H_j$ 及其伴随的有界线性组合构成，$L_i$ 是相同意义的标量块算子。配合 (13) 第一式和 Hilbert–Schmidt 迹估计，只需控制
$$
 \|S_0^{1/2}J L_i^* H_j S_0^{1/2}\|_2^2
 \le\lambda^{-1}\operatorname{tr}U_\lambda L_i^*H_jH_j^*L_i .
$$
乘 $\lambda^\beta$ 积分后至多常数倍 $\mathcal D$，因为 $L_i^*H_j$ 仍逐块满足 (10)。这些可积上界与 $t$ 无关（固定 $u$），故可在积分号下逐次求导，证明 (11)。特别地，估计中没有 $\|J^{-1}\|$，也没有用维数乘算子范数。

## 4. 主项、一次项与二次项均按同一亏量估计

令
$$
 J_0=\operatorname{diag}(Y,Y),\qquad
 H_0=\operatorname{diag}(X-Y,Z-Y),\qquad J_u=J_0+uH_0,\qquad
 G=\begin{pmatrix}0&c(N-Z)\\Y-X&0\end{pmatrix}.
$$
于是 $T(t)=L(t)J_1+tG$，$F(L(t)J_0)=\|V(t)\|_q^q$。由 (6)，$\|G\|_q^q\lesssim\mathcal D$。只对 $tG$ 用普通二阶 Taylor，余项用 (8)：
$$
\begin{aligned}
 -\Delta(t)&=A(t)+t B(t)+\tfrac12 t^2 C(t)+O(|t|^q\mathcal D),\\
 A(t)&=F(L(t)J_1)-F(L(t)J_0),\\
 B(t)&=DF_{L(t)J_1}[G],\qquad C(t)=D^2F_{L(t)J_1}[G,G].
\end{aligned} \tag{14}
$$
这里 $A(t),B(t),C(t)$ 是标量函数，不是原题的矩阵块。$C$ 及其前两阶导由 (11) 控制。其余两项用沿 $u$ 的积分式：
$$
\begin{aligned}
 A(t)&=DF_{LJ_0}[L H_0]
 +\int_0^1(1-u)D^2F_{LJ_u}[L H_0,L H_0]\,du,\\
 B(t)&=DF_{LJ_0}[G]
 +\int_0^1 D^2F_{LJ_u}[L H_0,G]\,du .
\end{aligned}
$$
积分项连同前四阶 $t$ 导数均由 (11) 控制。两处线性项也有同一界：因 $LJ_0=V(t)\otimes Y$，其梯度为
$$
 q\big[(V(t)V(t)^t)^\beta V(t)\big]\otimes Y^{q-1}.
$$
前面的实二阶阵及前四阶导有统一界，每块与 $H_0,G$ 配对的实部由 (10) 控制为 $O(\mathcal D)$，而非仅 $O(\sqrt{\mathcal D})$。这正是选择以同形正阵为展开起点的原因。

由同时翻转第二行和第二列，$A(t),C(t)$ 为偶函数，$B(t)$ 为奇函数，$A(0)=0$。故 (14) 右侧前三项合为某个常数乘 $t^2$ 加 $O(t^4\mathcal D)$。因 $q>2$，该二次系数恰是 $-\Delta''(0)/2$。代回 (14) 证明 (1)。

## 5. 直接的尺度表述及取等

任意原表的对角范数为 $a_0,d_0>0$，交叉范数为 $b_0,c_0$。若
$$
 \frac{\min(a_0,d_0)}{\max(a_0,d_0)}\ge\delta,\qquad
 \frac{\max(b_0,c_0)}{\max(a_0,d_0)}\le t_*(q,\delta),
$$
则由齐次性与 (1) 得两列上界。交叉全零时直接取等；其余情形由 L06 的取等分类（任意补零尺寸均允许）给出共同张量必要性，充分性直接。对角线也可换成另一条。这里没有给出所有尺度的比较。

## 6. 共轭指数的下界扇区

设 $p=q/(q-1)$。第 5 节的尺度表述改用 Schatten $p$ 范数、反转不等号，并允许另取 $t_*(p,\delta)>0$，仍成立。若标量表 $V$ 的 $p$ 梯度 $J=(V V^t)^{p/2-1}V$ 含负项，**外部引用** [Davis 团队 Signed comparison](https://itsdavis.com/solved-conjectures/results/audenaert-norm-compression/signed/)；这里不声称已经独立复核其全部证明。若 $J\ge0$，按 L06a §4 每槽乘单位对偶支撑，得矩阵 $Y'$ 满足 $C_q(Y')=J,\ \operatorname{Re\,tr}(Y')^*T=\|V\|_p^p$。归一化 $\max(a_0,d_0)=1$，则当交叉范数趋零时 $J$ 一致趋于 $\operatorname{diag}(a_0^{p-1},d_0^{p-1})$，两对角项均不小于 $\delta^{p-1}$。故对足够小的交叉范数，$J$ 满足第 5 节的上界尺度条件（可用参数 $\delta^{p-1}/2$ 再缩小交叉上限）。由 $\|Y'\|_q\le\|J\|_q=\|V\|_p^{p-1}$ 和 Hölder 即得。此处的紧性仅在**标量表**上使用，不涉及任何矩阵的谱或维数。

**依赖边界。** 上界采用 L06 的加权差商引理与 [Heinävaara 的二维实等距嵌入](https://arxiv.org/abs/2310.03227)；低指数含负项时另用上列 Signed 结果。未把外部输入当作本研究的成果。未给出统一于 $q\to2$ 或 $\delta\to0$ 的常数。
