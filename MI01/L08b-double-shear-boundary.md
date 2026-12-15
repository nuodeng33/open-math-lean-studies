# L08b：单大槽角点的双剪切展开与两列表的统一边界邻域

**定理 A。** 固定 $2<q\le3$，记
$$
 \alpha=q-2,\quad s=q/2,\quad \beta=\alpha/2,\quad
 F(R)=\operatorname{tr}|R|^q,\qquad J_q(R)=(RR^*)^\beta R .
$$
存在 $\varepsilon_q>0$，使
$$
 V=\begin{pmatrix}1&a\\d&t\end{pmatrix},
 \quad 0<a\le d\le\varepsilon_q,\quad 2ad\le t\le\varepsilon_q,
 \qquad \Lambda_{ij}=J_q(V)_{ij}/V_{ij}^{q-1}
$$
满足：四权均正，对所有相容有限复矩形四块阵 $T$，
$$
 \boxed{\quad F(T)\le\sum_{ij}\Lambda_{ij} F(T_{ij}).\quad}\tag{1}
$$
取等恰为补零及分块行列酉变换后的 $V\otimes Y$。常数与矩阵尺寸、秩、$a/d$ 和 $t/d$ 无关。定义权的表近角点，待测表则完全自由。共轭指数的加权对偶式同 [L08](L08-triangular-stability.md) §5。

**定理 B。** 对每个固定 $2<q\le3$，存在 $\delta_q>0$，使任意两行两列非负标量定权表经齐次归一化为最大元一后，只要最小元不超过 $\delta_q$，便有 (1)（零槽限定 $T$ 的该块为零并删去该权）。特别地，对实际块范数表 $C_q(T)$，上述尺度条件足以给出普通上界 $\|T\|_q\le\|C_q(T)\|_q$。结论不含无条件的正内点，不丢弃一般三列问题，也不声称 $\delta_q$ 已数值算出。

定理 A 的目标角点包括 $a=d=t\downarrow0$，不能直接用 [L08a](L08a-dominant-column.md) 的小列总量吸收。关键是先**精确扣除右下小槽的 $t^q$ 主项**，不能把总余项按 $t^q$ 估算后丢掉。下述经典证明用 [L06b](L06b-dimension-free-diagonal.md) 式 (8)、(9) 的二维实嵌入推论，外部输入为 [Heinävaara, *Tracial joint spectral measures*, Corollary 1.5](https://arxiv.org/html/2310.03227v1)。未 Lean，未主张首创。

## 1. 目标亏量与标量系数

补零到同阶方块。用分块行列酉变换写
$$
 T=\begin{pmatrix}Y&aX\\dZ&tN\end{pmatrix},\qquad
 Y,Z\succeq0,\quad
 \begin{cases}X\succeq0,&a\ge dt,\\ N\succeq0,&a<dt.\end{cases}
$$
先对第一列用两个独立左极分解，再对第二列的指定块用右极分解。各形状不要求单位范数。记
$$
 U=X-Y,\quad D=Z-Y,\quad W=N-Y,\qquad
 \ell(A)=\operatorname{tr}Y^\alpha A A^*,\quad \ell'(A)=\ell(A^*),
 \quad [A,B]=\operatorname{Re\,tr}Y^\alpha A B^* .
$$
对任意形状 $M$ 记
$$
 b_M=F(M)-F(Y)-DF_Y[M-Y],\qquad
 k_M=b_M-s\ell(M-Y).
$$
由 L08 §1–2 及 L08a §2，
$$
 b_M\gtrsim F(M-Y)+\ell(M-Y)+\ell'(M-Y),\qquad
 k_M\ge0,\quad k_M\gtrsim b_M \text{ 若 } M\succeq0 . \tag{2}
$$
其中 $k_M$ 正是 $MM^*$ 相对 $Y^2$ 的迹 $s$ 次幂一阶余差。置
$$
 g=adt,\qquad P=(a^2+g)b_X+d^2 b_Z+(g+d^2t^2)b_N .
$$
下文 $O,\lesssim$ 常数只依赖 $q$，$o(P)$ 意味着绝对值至多 $\omega_q(r)P$，其中 $r=\max(d,t)\downarrow0$、$\omega_q(r)\to0$，一致于所有允许尺寸、形状和尺度。目标是
$$
 \Psi:=\sum_{ij}\Lambda_{ij}F(T_{ij})-F(T)
 = a^2 k_X+d^2 k_Z+g\,[k_X+k_N+s\ell(X-N)]+d^2t^2 k_N+o(P).
 \tag{3}
$$

设 $w_{ij}=V_{ij}J_q(V)_{ij}$。有
$$
 w_{12}=a^2+g+o(a^2+g),\quad w_{21}=d^2+o(d^2),\quad
 w_{22}=t^q+g+d^2t^2+o(g+d^2t^2).\tag{4}
$$
证明：$S=VV^t$ 的大特征值 $\lambda_+=1+O(d^2)$，由两个对角元的差离零及非对角元 $d+at=O(d)$ 直接得到。小者 $\lambda_-=(t-ad)^2/\lambda_+$，$\lambda_-^\beta=t^\alpha+O(t^\alpha(ad/t+d^2))$。写
$M=S^\beta=\lambda_-^\beta I+L(S-\lambda_- I)$，其中差商 $L=1+o(1)$。于是 $M_{11}=1+o(1),\ M_{12}=(d+at)L$，且
$$
 M_{22}=\lambda_-^\beta+L(d^2+t^2-\lambda_-),\qquad
 t^2-\lambda_-=O(adt+d^2t^2).
$$
代入 $w_{12}=a^2 M_{11}+atM_{12}$，$w_{21}=d^2 M_{22}+dM_{12}$，$w_{22}=t^2 M_{22}+atM_{12}$ 即得 (4)，尤其 $a^2t^2\le t g$。所有权严格为正。

取
$$
 T_0=V\otimes Y,\quad H=\begin{pmatrix}0&aU\\dD&0\end{pmatrix},\quad
 K=\begin{pmatrix}0&0\\0&tW\end{pmatrix},\quad
 \mathcal B(R,B)=F(R+B)-F(R)-DF_R[B].
$$
因常数及一阶项逐项抵消，
$$
 \Psi=w_{12}b_X+w_{21}b_Z+w_{22}b_N-\mathcal B(T_0,H+K).\tag{5}
$$

## 2. 双剪切下的统一 Hessian 比较

记 $Q_R(B,C)=D^2F_R[B,C]$，只写一个方向时表示二次型。令
$$
 L_x=\begin{pmatrix}1&0\\x&1\end{pmatrix},\quad R_y=L_y^t,\qquad
 A_{x,y}(E)=L_x\operatorname{diag}(Y,E)R_y .
$$
标量块算子省略 $\otimes I$。对 $0\le u\le1$，取
$$
 E_u=(t-ad)Y+utW,\qquad T_0+uK=A_{d,a}(E_u).
$$
核心估计是：对 $G$ 为 $H,dK$ 及二者之和，
$$
 f_G(x,y)= Q_{A_{x,y}(E_u)}(G)-Q_{A_{x,y}(0)}(G)
 \quad\Longrightarrow\quad
 \sup_{|x|,|y|\le1/2,\ |\sigma|\le2}|\partial^\sigma f_G(x,y)|=o(P).
 \tag{6}
$$
这条估计也允许 $G$ 再左右乘任意固定有界的标量块算子（常数可依赖其范数界）。**必须先把 $K$ 乘 $d$**，否则所需统一界一般不由以下推导给出。

### 2.1 函数值的统一小量

写 $e_R(B)=\operatorname{tr}|R|^\alpha B^*B+\operatorname{tr}|R^*|^\alpha BB^*$。由 (2)，上述所有 $G$ 均满足
$$
 e_{I_2\otimes Y}(G)\lesssim P,\qquad F(G)\lesssim d^\alpha P . \tag{7}
$$
例如 $F(dK)\lesssim (dt)^\alpha d^2 t^2 b_N$。标量块算子与 $I_2\otimes Y$ 可交换。由 L06b 式 (9)，把方向换成 $zG$ 并取 $z=\|A-B\|_q/\|G\|_q$，得
$$
 |Q_A(G)-Q_B(G)|\lesssim\|A-B\|_q^\alpha\|G\|_q^2 . \tag{8}
$$
零范数时直接成立。在 $|x|,|y|\le1$ 上，将 $E_u$ 换为 $(t-ad)Y$，矩阵变动的 $F$ 值至多常数乘 $t^q b_N\le t^\alpha d^{-2}P$。故由 (7)、(8)，Hessian 变化至多
$$
 O\big((t^\alpha d^{-2}P)^{\alpha/q}(d^\alpha P)^{2/q}\big)
 =O(t^{\alpha^2/q}P).
$$

其余比较仅在张量基点之间。若实二阶标量阵 $B_1,B_2$ 有界且距离趋零，则
$$
 |Q_{B_1\otimes Y}(G)-Q_{B_2\otimes Y}(G)|
 \le o(1)e_{I_2\otimes Y}(G).\tag{9}
$$
事实上对角化 $Y$ 后，基点是 $y_i B_l$ 的直和。Hessian 按单个内部指标和不同指标的无序对相加：这是二阶项在逐块同时变号下不变、而块对角方向由直和可加所致。对每一对非零总权的指标，除以较大的 $y_i,y_j$ 作齐次归一化，基点为有界的至多四阶阵；$F$ 为有限维实 $C^2$，故二次型的变化不超过 $o(1)$ 乘方向的 Hilbert–Schmidt 范数平方。乘回权 $\max(y_i,y_j)^\alpha$ 后求和即得 (9)。双零指标二次型为零。这里没有用随维数增长的紧性。以 $E=(t-ad)Y$ 和 $0$ 使用 (9)，得到 $|f_G|=o(P)$；单个 $Q$ 也为 $O(P)$，由 L08 式 (7) 和 (7)–(9) 得到。

### 2.2 分别控制剪切轴的三阶导数

固定 $y$，沿 $x$ 作左剪切。对任意固定阵 $B$，有
$$
 \left|\partial_x^k Q_{L_x B}(G)\right|
 \lesssim e_B(G)+e_B(L_0'{}^*G),\qquad 0\le k\le3,\quad |x|\le1,
 \tag{10}
$$
其中 $L'_0=\left(\begin{smallmatrix}0&0\\1&0\end{smallmatrix}\right)$。这是 L06b §3 的相对微分，但这里 $B$ 不要求正半定。为给出所需的确切权，记
$$
 C=B^*B,\quad D_x=B^*L_x^*L_xB,\quad
 S=(C+\lambda I)^{-1},\quad R=(D_x+\lambda I)^{-1}.
$$
由 $D_x\asymp C$（正阵序）及 $\|B S^{1/2}\|_\infty\le1$，逆阵微分给
$\|S^{-1/2}(\partial_x^k R)S^{-1/2}\|_\infty\lesssim1$：每个正阶项是
$R B^*M_1 B R\cdots B^*M_j B R$，$M_i$ 一致有界。又
$$
 BR=[I-BRB^*(L_x^*L_x-I)]B S,\qquad
 \lambda\|BRv\|^2\lesssim\langle v, C S v\rangle .
$$
故 $|\langle v,\partial_x^k(I-\lambda R)v\rangle|\lesssim\langle v,C S v\rangle$，正阶时用两端 $BR$、中间 $BRB^*$ 有界，零阶用算子单调。于是 L08 式 (9) 首项的积分微分由常数乘 $\operatorname{tr}C^\beta G^*G$ 控制。第二项的被积式为
$\lambda^\beta\operatorname{tr}R E R E$，$E=B^* L_x^*G+G^*L_x B$。微分后，用上列第一项逆阵界及 Hilbert–Schmidt 的 Cauchy–Schwarz，积分由常数乘
$$
 \sum_{M\in\{I,L_0'{}^*\}}\int_0^\infty\lambda^\beta
   \|S^{1/2}(B^* M G+G^*M^* B)S^{1/2}\|_2^2\,d\lambda
 \lesssim e_B(G)+e_B(L_0'{}^*G)
$$
控制，最后用了 L08 式 (9)。这些可积界不含 $x$，也无需 $B^{-1}$。右剪切取伴随即可。

为在 (10) 中使用 $B=A_{0,y}(E_u)$ 或 $A_{0,y}(0)$，还需 $e_B(G)\lesssim P$ 及其有界标量变换版。这从 §2.1 的单个 $Q_B(G)\lesssim P$ 即得，因为
$Q_B(G)\ge(q/2)e_B(G)$：L08 式 (9) 保留首项，再对伴随重复并平均。右侧的情形同理。因此 $f_G$ 在每一坐标轴上的三阶以内偏导均为 $O(P)$。

### 2.3 从函数小量到二阶小量，包括混合偏导

各个固定尺寸下 $f_G$ 对 $(x,y)$ 光滑：剪切不改变秩，参数方形上所有非零奇异值对这一个固定输入远离零；在 Hermitian dilation 的迹函数中，可将 $|z|^q$ 于零附近改为光滑恒零函数，保留全部在用谱点的零至二阶导数，因此不改 Hessian。这一步不将该输入的谱隙用于估计。

若 $P=0$ 则各方向全零。否则将 $f_G$ 除以 $P$，其上确界为 $\omega=o(1)$，单轴三阶导有统一界。对内方形，中心差分给单轴二阶导数 $O(\omega/h^2+h)$，一阶导数 $O(\omega/h+h^2)$。对混合项记 $\delta_{i,h}$ 为步长 $h$ 的一阶中心差分。先有
$\|\delta_{1,h}\delta_{2,h} f_G/P\|_\infty\le\omega/h^2$；再将步长逐次减半。每次差异为 $O(h)$，因为
$$
 \delta_{1,h/2}\delta_{2,h/2}-\delta_{1,h}\delta_{2,h}
 =\delta_{2,h/2}(\delta_{1,h/2}-\delta_{1,h})
  +\delta_{1,h}(\delta_{2,h/2}-\delta_{2,h}),
$$
括号内由对应单轴三阶导给 $O(h^2)$，外差分只用 $O(h^{-1})$ 的上确界算子范数。几何求和再取极限，混合偏导也为 $O(\omega/h^2+h)$。取 $h=\omega^{1/3}$（零时结论显然）即得 (6)。故未由分别有界的纯二阶导直接猜测混合二阶导有界。

## 3. 取出小槽主项和相干交叉项

置 $P_0=\operatorname{diag}(Y,0)$，$P_1=A_{d,a}(0)=\binom{1}{d}(1,a)\otimes Y$，$T_u'=T_0+uK$。从 (6) 得
$$
\begin{aligned}
 Q_{T_u'}(K)&=Q_{\operatorname{diag}(Y,E_u)}(K)+ Q_{P_1}(K)+o(P),\\
 Q_{T_u'}(K,H)&=Q_{P_1}(K,H)+o(P),\\
 Q_{T_1'+vH}(H)&=Q_{P_0}(H)+o(P)\qquad(0\le v\le1).
\end{aligned}\tag{11}
$$
逐条说明。第一式中 $f_{dK}$ 在 $(x,y)\mapsto(-x,-y)$ 下不变，由同时翻转第二块行、列可见。因此零点梯度为零，(6) 给出
$|f_{dK}(d,a)-f_{dK}(0,0)|\le o(P)(a^2+d^2)$。除以 $d^2$，用 $a\le d$ 及 $Q_{P_0}(K)=0$。第二式将 (6) 极化到 $(dK,H)$，在 $(0,0)$ 的混合项为零，因为块对角和反对角方向之间无交叉；用一阶小量乘 $a+d$ 后除以 $d$。第三式先用 (8)、$F(H)\lesssim d^\alpha P$ 去掉 $vH$，再用 (6) 函数值及 (9) 将 $P_1$ 换成 $P_0$。

对 $\mathcal B(T_0,H+K)$ 先走 $K$ 再走 $H$，由沿线段积分，
$$
\begin{aligned}
 \mathcal B(T_0,H+K)
 &=\int_0^1(1-u)Q_{T_u'}(K)\,du
   +\int_0^1 Q_{T_u'}(K,H)\,du
   +\int_0^1(1-v)Q_{T_1'+vH}(H)\,dv\\
 &=\mathcal B((t-ad)Y,tW)
       +\tfrac12 Q_{P_1}(K)+Q_{P_1}(K,H)+\tfrac12 Q_{P_0}(H)+o(P).
\end{aligned}\tag{12}
$$
第一项为 $t^q b_N+o(P)$。事实上 $z=ad/t\le1/2$，由齐次性它等于
$t^q(1-z)^q\mathcal B(Y,W/(1-z))$。函数 $\xi\mapsto\mathcal B(Y,\xi W)$ 凸且在 $[-3,3]$ 上介于零与 $O(b_N)$（L08 式 (7) 积分及 (2)），所以在 $[1,2]$ 上 Lipschitz 常数 $O(b_N)$。总误差至多 $O(t^q z b_N)=O(t^\alpha g b_N)=o(P)$。

对 $P_0$ 的 Hessian 由奇异基的差商直接得到（亦见 L06 式 (2)），
$$
 Q_{P_0}(B)=Q_Y(B_{11})+q\ell(B_{12})+q\ell'(B_{21}).\tag{13}
$$
这里 $B_{22}$ 在零谱块上无贡献。对 $P_1$，左右分别以第一列为 $(1,d)^t,(1,a)^t$ 的归一化向量、行列式为一的正交阵作基变换，得到 $\rho P_0$，$\rho=\sqrt{(1+a^2)(1+d^2)}$。相应方向变为
$$
 \widetilde K=\frac{t}{\rho}
 \begin{pmatrix}adW&dW\\aW&W\end{pmatrix},\qquad
 \widetilde H=\frac1\rho
 \begin{pmatrix}
 a^2U+d^2D&aU-ad^2D\\
 dD-a^2dU&-ad(U+D)
 \end{pmatrix}.
$$
由 (13)、齐次性及 (2)，
$$
\begin{aligned}
 \tfrac12 Q_{P_1}(K)&=s d^2t^2\ell(W)+o(P),\\
 Q_{P_1}(K,H)&=q g [W,U]+o(P),\\
 \tfrac12 Q_{P_0}(H)&=s a^2\ell(U)+s d^2\ell(D).
\end{aligned}\tag{14}
$$
具体地 $\widetilde K_{11}$、$\widetilde K_{21}$ 的二次量分别是 $O(a^2d^2t^2 b_N)$、$O(a^2t^2b_N)$，后者也为 $o(P)$ 因 $a^2t^2\le t g$。$\widetilde H$ 全部在用二次量为 $O(P)$，且右上角的 $ad^2 D$ 项给 $o(P)$ 的平方贡献；混合误差用 Cauchy–Schwarz。主项缩放系数 $\rho^{\alpha-2}=1+o(1)$，$D$ 自伴使 $\ell'(D)=\ell(D)$。尤其左下方向的 $N,Z$ 交叉不被误算作 $N,X$ 同阶项。

将 (12)、(14) 代入 (5)，由 (4) 和 $q=2s$ 恰得 (3)。若 $a\ge dt$，则 $g\le a^2,\ d^2t^2\le g$，$X,Z$ 正半定。$a^2 k_X+d^2 k_Z$ 控制对应的 $b$，余下的 $g b_N$ 由 $g k_N$ 及
$\ell(N-Y)\le2\ell(N-X)+2\ell(X-Y)$ 控制。若 $a<dt$，则 $a^2<g<d^2t^2$，$N,Z$ 正半定，交换 $X,N$ 的角色同证。故 (3) 的非余项部分始终 $\gtrsim P$。缩小 $\varepsilon_q$ 可吸收余项，定理 A 成立，且零亏量迫 $X=Y=Z=N$，反向直接。

## 4. 覆盖全部归一化两列表边界

考虑最大元为一的非负实二阶表，按边界表的非零项数分类，各邻域均取相对拓扑。先只证各邻域中的**四个元素全正的定权表**（无需对称正定）：

1. 三个非零项。将缺槽移到左下并以其对面槽归一，使用 L08。这里归一后另两个数 $a,d$ 可能大于一，但都位于某一固定正紧区间。L08 的证明逐式仍成立：式 (4) 的积分在 $[1,2]$ 给一致下界，$a,d$ 有界使 $F(aU),F(dD)$ 分别被常数倍 $a^2 F(U),d^2 F(D)$ 控制，$L'$ 范数有界，式 (10) 只需相应缩小 $\tau$ 范围，$j_{21}$ 的标量差商在有界区间仍有严格正下界。故缺槽充分小时支撑成立。
2. 两个非零项。若共列或共行，转置及置换后用 L08a 的第一推论。若分居两对角，使用 [L06c](L06c-weighted-support.md) 的对角邻域定理；两非零槽在此固定边界点附近的范数比有正下界。
3. 一个非零项。把最大槽置于左上，转置使 $a\le d$。当 $t\ge2ad$ 用定理 A；若 $t\le2ad$，用 L08a 第三推论取 $K=2$。

上面的转置在块表上取整体伴随，权同时转置。每个邻域内允许定权项为零时，可用该邻域内的正元素表逼近；测试 $T$ 固定且在缺槽为零，故只需在非零槽使用权的连续性。由此全部边界点都有相对开邻域满足所述支撑。归一化表集紧，边界邻域并集的补集若非空，最小元在该紧补集上有正下界，取其一半即可。定理 B 得证。

**依赖与范围。** 本稿的角点估计只需 L08 的基础二次型界及 L06b 经二维实嵌入得到的 Hessian Hölder 控制；边界拼合另用 L06c、L08、L08a。下界的加权对偶不调用 Davis Signed，但若要在低指数对原压缩表直接作比较，仍须检查其梯度符号和落点，不能在这里跳过该义务。未对四个正项都离零的整个紧区作统一排除。

