# L08c：近正交的两组射线可独立散开，列数不限

固定 $2<q\le3,\ 0<\delta\le1$，置 $\alpha=q-2,\ s=q/2,\ \beta=\alpha/2$，
$F(U)=\operatorname{tr}|U|^q,\ J_q(U)=(UU^*)^\beta U$。取任意两个有限非空列集 $G,E$，正欧氏单位向量 $u=(u_j)_{j\in G}, v=(v_j)_{j\in E}$。以 $\odot$ 表逐项乘法，考虑定权表
$$
 V=\begin{pmatrix}
     a u^t & t c (v\odot n)^t\\
     t(u\odot m)^t & d v^t
   \end{pmatrix},\qquad
 \delta\le a,d\le1,\quad 0\le c\le1,\quad
 |m_j-1|,\ |n_j-1|\le\varepsilon .
$$

**定理。** 存在只依赖 $q,\delta$ 的 $t_*,\varepsilon_*>0$，使 $0<t\le t_*,\ 0\le\varepsilon\le\varepsilon_*$ 时，对 $I=\{(i,j): V_{ij}>0\}$ 上的权 $\Lambda_{ij}=J_q(V)_{ij}/V_{ij}^{q-1}$，有
$$
 \boxed{\qquad F(T)\le\sum_I\Lambda_{ij}F(T_{ij}).\qquad}\tag{1}
$$
这里 $T$ 是相容有限复矩形块阵，$I$ 外为零，$I$ 内任意。所有在用权正，取等恰为补零及逐块行列酉变换后的 $V\otimes Y$。对实际块范数表取权即为普通上界；任意输入的加权对偶与 [L08](L08-triangular-stability.md) §5 相同。两组内允许逐列独立改变斜率，常数不含列数、最小列质量、块尺寸、秩或 $c$ 的正下界。整零列可删去。该条件**强于**仅要求两行夹角趋于直角；没有控制任意远离两簇的异常斜率。

方法：先把 [L06c](L06c-weighted-support.md) 的两列支撑加强为对未归一化形状的定量亏量。然后对重复列的输出 Gram Jensen 余量和分组后的共同形状亏量分别计账。最后以两个不同的行锚跟踪定权表扰动；不能用无权的连续性把近正交情形从两列直接外推。证明用 [L06b](L06b-dimension-free-diagonal.md) 由 [Heinävaara, Corollary 1.5](https://arxiv.org/html/2310.03227v1) 得到的二维 Taylor 估计，并用 [L08b](L08b-double-shear-boundary.md) 的相对 Hessian 引理。经典证明，未 Lean，未主张首创。

## 1. 通用估计及两列定量输入

写
$$
 b_R(U)=F(U)-F(R)-DF_R[U-R],\quad
 e_R(H)=\operatorname{tr}|R|^\alpha H^*H+\operatorname{tr}|R^*|^\alpha HH^*.
$$
由 L08 式 (7) 沿线段积分及其下界，
$$
 b_R(R+H)\asymp F(H)+e_R(H),\qquad
 b_A(C)\lesssim b_A(B)+b_B(C),\qquad b_A(B)\asymp b_B(A).\tag{2}
$$
三点式只需把增量拆成两项，用 L08 式 (7) 第二条改权。以下隐常数只依赖 $q,\delta$。对正半定 $A$ 用 $\ell_A(H)=\operatorname{tr}A^\alpha H H^*$，并记
$$
 k_A(H)=\mathfrak D(HH^*,A^2)=b_A(H)-s\ell_A(H-A),
$$
后一个等式用于同阶方阵，$\mathfrak D$ 如 [L08a](L08a-dominant-column.md) §1。$k_A(H)\ge0$，$H\succeq0$ 时 $k_A(H)\asymp b_A(H)$。对任意基点 $R$ 和同形 $H$ 还成立
$\mathfrak D(HH^*,RR^*)\le b_R(H)$，直接展开即可。

**两列定量引理。** 记 $D(t)=\left(\begin{smallmatrix}a&tc\\ t&d\end{smallmatrix}\right)$，形状 $W=\left(\begin{smallmatrix}X&N\\Y&Z\end{smallmatrix}\right)$ 已补零到同阶，并用分块行列酉变换使 $X,Y,Z\succeq0$。写
$$
 \mathcal G_V(W)=\sum_{ij}V_{ij}J_q(V)_{ij}F(W_{ij})-F((V_{ij}W_{ij})_{ij}).
$$
则对充分小 $t>0$，
$$
 \mathcal G_{D(t)}(W)\gtrsim t^2\mathcal E,\qquad
 \mathcal E=b_Y(X)+b_Y(Z)+c b_Y(N).\tag{3}
$$
此外 $D_{ij}J_q(D)_{ij}$ 的两个对角权均 $\asymp1$，左下、右上权分别 $\asymp t^2,\asymp ct^2$。后一条由 L06c 式 (5) 或二阶标量谱差商直接得到。未要求各形状单位范数。

**证明 (3) 的二阶部分。** 用 L06b §§1–2 的 $L,K,E,H_1,H_2,\theta,r=1-2/q$，以及 L06c §1 的 $G_0=H_2+c^2H_1$。$H_2\asymp1,\ c^2H_1\asymp c$；$c=0$ 取乘积极限。设 $x_i,z_j$ 为 $X,Z$ 谱值，$U_i=x_i^q,\ V_j'=z_j^q$。用这两组基表示 $N,Y$（$Y$ 自伴正保证反向元取共轭后正是此同向元），置 $v_{ij}=(c N_{ij},Y_{ij})^t$。由 [L06](L06-diagonal-hessian.md) 式 (2) 和 L06c 式 (3)–(5)，$\mathcal G_{D(t)}$ 的 $t^2$ 系数除以 $s$ 等于
$$
\begin{aligned}
 B_2={}&r G_0\,[\theta F(X)+(1-\theta)F(Z)]\\
 &+(1-r)[H_2 F(Y)+c^2 H_1 F(N)]
   -\sum_{ij}v_{ij}^* E(a x_i,d z_j)v_{ij}.
\end{aligned}
$$
以下说明 $B_2\gtrsim\mathcal E$。写 $w=\theta U_i+(1-\theta)V_j'$, $m'=U_i+V_j'$，$\xi=(U_i-V_j')/m'$（双零项加权后置零）。定义
$$
 I_B=r[\theta F(X)+(1-\theta)F(Z)]+(1-r) F(B)-\sum w^r|B_{ij}|^2 .
$$
依 L06 式 (7) 的插值估计，末项不超过 $[\theta F(X)+(1-\theta)F(Z)]^r F(B)^{1-r}$，故 $I_B\ge0$；质量未归一时先分别归一两谱，并将混合权按相应质量重配，零质量取极限。于是
$$
 B_2=\sum v_{ij}^*\mathcal M(U_i,V_j')v_{ij}
             +H_2 I_Y+c^2 H_1 I_N,\qquad
 \mathcal M=w^r\operatorname{diag}(H_1,H_2)-E .
$$
矩阵下界、配方和比值估计 L06b 式 (3) 是逐谱对的，不需要单位质量，故
$$
 \sum(m')^r[\xi^2(|Y_{ij}|^2+c|N_{ij}|^2)+c|N_{ij}-Y_{ij}|^2]
          + I_Y+c I_N\lesssim B_2 .\tag{4}
$$
具体地配方给 $c\lambda |N_{ij}-(K/\lambda)Y_{ij}|^2$，其中 $\lambda=c\mathcal M_{11}\gtrsim(m')^r$ 且 $|K/\lambda-1|\lesssim|\xi|$；$c=0$ 只保留其余项。由
$|w^r-\theta U_i^r-(1-\theta)(V_j')^r|\lesssim(m')^r\xi^2$，以及 $\theta,1-\theta$ 一致正，可知
$$
 D_X(Y)+D'_Z(Y)+cD_X(N)+cD'_Z(N)\lesssim B_2 ,
$$
其中 $D_X(A)=rF(X)+(1-r)F(A)-\operatorname{tr}X^\alpha A A^*$，$D'_Z$ 用 $Z,A^*A$。各项由 Hölder 和 Young 非负。按两谱基的标量亏量比较，$D_X(Y)\gtrsim b_Y(X)$，$Z$ 同理。再取 $B=(Y+N)/2$，由 $D_X(B)\ge0$，
$$
 (1-r)\left[\tfrac12(F(Y)+F(N))-F(B)\right]\le
 \tfrac12(D_X(Y)+D_X(N))+\tfrac14\ell_X(N-Y).
$$
乘 $c$，用 (4) 及 Clarkson 得 $c F(N-Y)\lesssim B_2$。对 $\operatorname{diag}(X,Z)$ 改权到 $\operatorname{diag}(Y,Y)$，以仅右上块为 $N-Y$ 作方向，用 L08 式 (7) 第二条及 (4)，得 $c e_Y(N-Y)\lesssim B_2$。由 (2) 完成二阶部分。

**相对微分的用法。** 记 $Q_R(H,K)=D^2F_R[H,K]$，$Q_R(H)=Q_R(H,H)$。若 $L(x)$ 为二阶标量矩阵（作用在块行，隐含张量单位阵），连同其逆及一至三阶导数一致有界，则有
$$
 |\partial^\sigma Q_{L(x)J}(K)|\ \lesssim\
 \sup_{\|C\|_{\rm op}\le1} e_J(C K),\qquad |\sigma|\le3.\tag{5}
$$
这里 $J,K$ 任意同形，$C$ 也是二阶标量矩阵，常数可依赖上列界。右作用取伴随；双线性版由极化得两方向上界之和。方向本身再乘导数有界的标量矩阵时，用乘积法则即可。本式即 L08b 式 (10) 的证明：置 $S=(J^*J+\lambda I)^{-1}$、$R=(J^*L^*LJ+\lambda I)^{-1}$。则 $R\asymp S$，正阶导为 $RJ^*M_1 JR\cdots J^*M_k JR$ 之和，$M_i$ 为 $L^*L$ 的有界偏导。由 $\|JS^{1/2}\|_{\rm op}\le1$ 及
$JR=[I-JRJ^*(L^*L-I)]JS$，有
$\|S^{-1/2}(\partial^\sigma R)S^{-1/2}\|_{\rm op}\lesssim1$ 和
$|\langle v,\partial^\sigma(I-\lambda R)v\rangle|\lesssim \langle v,J^*J S v\rangle$。
代入 L08 式 (9)，首项积分由 $\operatorname{tr}|J|^\alpha K^*K$ 控制；第二项中两份 $J^*L^*K+K^*LJ$ 求导后仍只用 $J^* C K+K^* C^* J$。用上面的逆界和 Hilbert–Schmidt Cauchy–Schwarz 后，由 L08 式 (9) 末式得到 (5)。为得到独立于参数的可积控制函数，可先把 $C$ 拆成四个矩阵单位。全程不需 $J$ 可逆。

**证明 (3) 的余项。** 令 $L_t=D(t)\otimes I$，$B_0=I_2\otimes Y$，$B_1=\operatorname{diag}(X,Z)$，$H=B_1-B_0$，$B_z=B_0+zH$，
$$
 G'=\begin{pmatrix}0&c(N-Z)\\Y-X&0\end{pmatrix}.
$$
按 $J_q(L_t B_0)=J_q(D(t))\otimes Y^{q-1}$ 精确消掉常数及一次项，得
$$
 \mathcal G_{D(t)}(W)=\sum D_{ij}J_q(D(t))_{ij} b_Y(W_{ij})
                     -b_{L_t B_0}(L_t B_1+tG').
$$
由 L06b 式 (8) 的无维 Taylor 估计，后一项为
$$
 \int_0^1(1-z)Q_{L_t B_z}(L_tH)\,dz
 +t\int_0^1 Q_{L_t B_z}(L_tH,G')\,dz
 +\frac{t^2}2 Q_{L_t B_1}(G')+O(|t|^q F(G')).
$$
由 (2)，$F(G')\lesssim\mathcal E$，且 $e_{B_z}(CK)\lesssim\mathcal E$ 对 $K=H,G'$ 及任何有界二阶标量 $C$ 成立：先以 $B_0$ 作权，此时 $C$ 与权对易，方向中含 $N$ 的部分自带 $c$；再依 L08 式 (7) 第二条改权。由 (5)，上面三项去掉外乘的 $t^j$ 后，至 $3-j$ 阶导数均为 $O(\mathcal E)$。标量权光滑，右上权每阶导数均带 $c$。因整体关于 $t$ 为偶函数且 $t=0$ 时为零，故
$\mathcal G_{D(t)}(W)=s t^2 B_2+O(|t|^q\mathcal E)$。这证明了 (3)。

## 2. 等斜率基表的两层亏量

以 $V^0$ 表示 $m_j=n_j=1$ 的表。写 $T_{ij}=V_{ij}W_{ij}$，两组的形状分别为 $(X_j,Y_j)^t$、$(N_j,Z_j)^t$；不活跃槽形状任取，以下均被相应权消去。定义合并形状
$$
 X_R=(u_j X_j)_{j\in G},\quad Y_R=(u_jY_j)_{j\in G},\quad
 N_R=(v_jN_j)_{j\in E},\quad Z_R=(v_j Z_j)_{j\in E}.
$$
横拼以同一组保留原有输入直和。$V^0(V^0)^*=D D^*$，故
$$
 \mathcal G_{V^0}(W)
   =\mathcal G_{D}(W_R)+\sum_{i,l=1}^2D_{il}J_q(D)_{il}\,\mathcal J_{W_{il}},
 \qquad
 \mathcal J_U=\sum_j p_j^2 F(U_j)-F(U_R)
             =\sum_j p_j^2\mathfrak D(U_jU_j^*,U_R U_R^*)\ge0 .\tag{6}
$$
这里 $W_{il}$ 在末项依次指四个形状族，$p=u$ 或 $v$，最后一等式来自 $U_R U_R^*=\sum p_j^2 U_j U_j^*$。

先将原块补成同阶 $n$，再将两行输出和每组总输入各补至 $M=n\max(|G|,|E|)$，必要时加虚拟全零输入。对组阵做两行两列酉变换使 $X_R,Y_R,Z_R$ 均正半定（树形三槽，极分解依次定规范）。仅保留行酉，撤销组内混合输入的酉并删除虚拟输入；把每个原列的输入分别补到 $M$，右酉使 $X_j,Z_j$ 各正半定。此时
$$
 A=(X_RX_R^*)^{1/2},\qquad B=(Z_R Z_R^*)^{1/2}
$$
正是刚才在组规范中得到的两个正半定对角形状。关联组内的左 Gram 及差的左 Gram 不因撤销右酉、补列零、再作逐列右酉而变。后续只使用原列许可的行列规范，不在扰动表上混列。

置
$$
\begin{aligned}
 R_0&=\sum_{G}u_j^2 b_A(X_j)+\sum_E v_j^2 b_B(Z_j),\\
 S_*&= b_A(B)+\sum_G u_j^2 b_B(Y_j)+c\sum_E v_j^2 b_A(N_j),\\
 P_*&=R_0+t^2 S_* .
\end{aligned}
$$
我们有
$$
                   \mathcal G_{V^0}(W)\gtrsim P_* .\tag{7}
$$
确实，$\mathcal J_X+\mathcal J_Z\gtrsim R_0$ 由正形状下的 $k\asymp b$ 得到。用 $\mathcal E_R$ 记 (3) 在组规范的右侧形状量。由 (2)，
$$
 b_A(B)+b_{X_R}(Y_R)+c b_{Z_R}(N_R)\lesssim\mathcal E_R .
$$
此处最后两个余差对同时右酉及补零不变。又
$$
\begin{aligned}
 \sum_G u_j^2 k_A(Y_j)
 &=\mathcal J_Y+\mathfrak D(Y_R Y_R^*,X_RX_R^*)\le\mathcal J_Y+b_{X_R}(Y_R),\\
 \sum_G u_j^2 \ell_A(Y_j-A)
 &\le2\ell_A(Y_R-X_R)+2\sum_G u_j^2\ell_A(X_j-A)
 \ \lesssim\mathcal E_R+R_0 .
\end{aligned}
$$
应用 $b=k+s\ell$ 后用 (2) 把 $b_A(Y_j)$ 改为 $b_B(Y_j)$。另一组带 $c$ 完全同理，故
$S_*\lesssim\mathcal E_R+R_0+\mathcal J_Y+c\mathcal J_N$，代入 (6)、(3) 即得 (7)。

## 3. 行锚消元和低维标量变化

置 $A_1=A,\ A_2=B,\ D_*=\operatorname{diag}(A,B)$，$S=VV^*$，$U_V=D_*(V\otimes I)$，$H_V=(V_{ij}D_{ij}')$，$D_{ij}'=W_{ij}-A_i$。本节标量矩阵右乘或左乘方块时隐含单位张量。用 $w_{ij}=V_{ij}J_q(V)_{ij}$。在两行**分别**以 $A_i$ 为锚展开，得到精确式
$$
\begin{aligned}
 \mathcal G_V(W)
   ={}&\psi(S)+\sum_{ij}w_{ij} b_{A_i}(W_{ij})-b_{U_V}(U_V+H_V)\\
      &+q\sum_{i,j,k}V_{ij} V_{kj}\,K_{ik}(S;D'_{ij}), \tag{8}\\
 \psi(S)={}&\sum_i (S^s)_{ii} F(A_i)-F(D_* S^{1/2}),\\
 K_{ik}(S;U)={}&
 \operatorname{Re\,tr}
 \left((S^\beta)_{ik}A_i^{q-1}-[(D_* S D_*)^\beta D_*]_{ik}\right)^*U .
\end{aligned}
$$
这是因 $\sum_j w_{ij}=(S^s)_{ii}$，$J_q(U_V)=(D_* S D_*)^\beta D_*V$。令 $\Delta$ 表示 $V$ 相对 $V^0$ 的变化（形状、规范和锚均不变）。则
$$
 S_{12}=O(t),\qquad \Delta S_{12}=O(\varepsilon t),\qquad
 \Delta S_{ii}=O(\varepsilon t^2).
$$
所有 $S$ 及删去或缩小非对角元的中间矩阵均在固定正定紧集内。

对 $S$ 的零至二阶偏导数有
$$
 |\partial^\sigma\psi(S)|\lesssim b_A(B),\qquad
 |\partial^\sigma K_{ik}(S;U)|\lesssim b_A(B)+F(U)+e_{A_i}(U)=:M_i(U).\tag{9}
$$
第一式，把 $\psi(S)$ 写成
$$
 (S^s)_{22}b_A(B)-b_{(I_2\otimes A) S^{1/2}}(D_* S^{1/2}).
$$
后一项沿 $I_2\otimes A$ 到 $D_*$ 的线段用 Hessian 积分，右作用版 (5) 连同 (2) 改权即得。第二式，把 $K_{ik}$ 写成
$J_q((I_2\otimes A_i)S^{1/2})-J_q(D_*S^{1/2})$
与 $E_{ik}(U) S^{-1/2}$ 的实配对，$E_{ik}(U)$ 仅 $(i,k)$ 块为 $U$。沿 $I_2\otimes A_i$ 到 $D_*$ 的线段积分一次，得 Hessian 双线性配对；同用 (5)，在 $I_2\otimes A_i$ 处标量右变换与两侧权均相容，沿线改权增加的 $F$ 项由 $M_i(U)$ 控制。这证明 (9)，无须对奇异矩阵幂本身求导。

由对角符号变换，$\psi,K_{ii}$ 关于非对角变量为偶，且在非对角变量为零时恒为零；$K_{ik}$ 在 $i\ne k$ 时为奇。因此
$$
 |\Delta\psi|\lesssim\varepsilon t^2 b_A(B),\quad
 |\Delta K_{ii}|\lesssim\varepsilon t^2 M_i(U),\quad
 |\Delta K_{ik}|\lesssim\varepsilon t M_i(U)\ (i\ne k).
$$
不带差号的 $K$ 也满足去掉 $\varepsilon$ 的相同界。每一列取 $p_j=u_j$ 或 $v_j$，再记 $\gamma_j=1$ 于 $G$、$\gamma_j=c$ 于 $E$。则 $V_{1j}V_{2j}=O(p_j^2t\gamma_j)$，对应的差多一个 $\varepsilon$；主槽 $V_{ij}$ 不变，弱槽平方 $O(p_j^2t^2\gamma_j^2)$，其差同样多一个 $\varepsilon$。又
$$
 |\Delta w_{ij}|\lesssim
 \begin{cases}
  \varepsilon t^2p_j^2&\text{主槽},\\
  \varepsilon t^2p_j^2\gamma_j&\text{弱槽}.
 \end{cases}
$$
这是把 $w_{ij}=\sum_k V_{ij}(S^\beta)_{ik}V_{kj}$ 展开并用相同奇偶性。亦由 $S_{12}>0$ 时 $(S^\beta)_{12}>0$（标量正差商），所有在用权正。把这些估计代入 (8)，由 (2) 知除第三项外的总变动绝对值 $\lesssim\varepsilon P_*$。特别在含 $N_j$ 的弱槽没有丢掉 $c$。

## 4. 输入空间变大时的余差比较

写 $U_0,U_1$ 及 $H_0,H_1$ 分别对应 $V^0,V$。可设 $0<\varepsilon\le1/2$，令 $K'=(H_1-H_0)/\varepsilon$。对 $G'=H_0,H_1,K'$，$l=0,1$，有
$$
 \begin{aligned}
 F(G')+e_{U_l}(G')&\lesssim P_*,\\
 \sup_{\|C\|_{\rm op}\le1}e_{U_l}(G' C)&\lesssim t^{-2\alpha/q}P_* .\tag{10}
 \end{aligned}
$$
第二式 $C$ 为任意作用在所有列指标上的标量矩阵，隐含张量单位阵。不能把输入指标的个数计入常数。

首先 $G'$ 各槽为 $D'_{ij}$ 乘系数，主槽至多 $C_0 p_j$，弱槽至多 $C_0 t\gamma_j p_j$。由按块行再按列用 Gram 范数三角，
$\|G'\|_q^2\le\sum\|G'_{ij}\|_q^2$。标量系数平方和有界，故加权 Jensen 和 (2) 给出 $F(G')\lesssim P_*$。对 $e$ 的输出部分，用
$U_l U_l^*\preceq C_0 D_*^2$ 及 $\beta$ 次幂算子单调，即使再右乘 $C$ 也不增加该上界。

输入部分按两组分开，用 $(R+T)^*(R+T)\preceq2R^*R+2T^*T$ 和各组系数欧氏范数，得
$$
 U_l^* U_l\preceq C_0\operatorname{diag}
 \left(I_G\otimes(A^2+t^2 B^2),\,I_E\otimes(B^2+t^2 A^2)\right).
$$
应用 $\beta$ 次幂。以组 $G$ 为例，对任意增量 $D'$，$0\le r'\le1$，有
$$
 \operatorname{tr}(A^2+(r')^2 B^2)^\beta D'^*D'
 \lesssim e_A(D')+(r')^\alpha F(B-A)^{\alpha/q} F(D')^{2/q}.\tag{11}
$$
确实用 $B^2\preceq2A^2+2(B-A)^2$，结合 L08 式 (8) 的 Ky Fan 估计及 Hölder 即得。主槽 $D'=X_j-A$ 取 $r'=t$，按 $u_j^2$ 求和，误差项由 Jensen 至多
$$
 C_0\, t^\alpha (P_*/t^2)^{\alpha/q} P_*^{2/q}
      = C_0\, t^{\alpha(1-2/q)}P_* .
$$
弱槽 $D'=Y_j-B$ 可粗用 $A^2+B^2$，两锚对调，以 (11) 和 Young 得 $O(e_B(D')+F(D')+F(B-A))$，权另有 $t^2 u_j^2$。另一组对调 $A,B$，弱槽保留 $t^2 c^2 v_j^2$，得 (10) 首式。为证第二式，统一用更大输入权 $C_0 I\otimes(A^2+B^2)^\beta$，该权与所有标量 $C$ 对易，故只需在上述主槽估计中改取 $r'=1$，造成 $t^{-2\alpha/q}$ 因子。这一点避免了按列数重复计算 $F(B-A)$。

现在取
$$
 L=I+(V^0)^\dagger(V-V^0),\qquad U_1=U_0L ,
$$
其中 $(V^0)^\dagger=(V^0)^*(V^0(V^0)^*)^{-1}$。有 $\|L-I\|_{\rm op}\lesssim t\varepsilon$。应用右作用版 L08 式 (10) 于基点 $U_0+zH_0$ 与方向 $H_0$，由 L08 式 (7) 改权和 (10)，积分得
$$
 |b_{U_1}(U_1+H_0 L)-b_{U_0}(U_0+H_0)|
       \lesssim t\varepsilon\, t^{-2\alpha/q}P_*\lesssim\varepsilon P_* .
$$
这里 $1-2\alpha/q>0$，且右作用产生的矩阵 $(LL^*-I)/(t\varepsilon)$ 是有界标量列变换。再令 $K''=(H_1-H_0L)/\varepsilon$。因 $K''=K'-H_0(L-I)/\varepsilon$，(10) 给出 $F(K'')+e_{U_1}(K'')\lesssim P_*$，后一项中额外的 $t^2$ 足以抵消 $t^{-2\alpha/q}$。由 (2)，函数
$\zeta\mapsto b_{U_1}(U_1+H_1+\zeta K'')$
在 $[-2,2]$ 上非负、凸且为 $O(P_*)$，所以在 $[-1,1]$ 上 Lipschitz 常数为 $O(P_*)$。比较 $\zeta=0,-\varepsilon$ 即完成 (8) 第三项的差估计。

综上，$\mathcal G_V(W)\ge\mathcal G_{V^0}(W)-C_0\varepsilon P_*\gtrsim P_*$，只需先按 (3) 选小 $t_*$，再按 (7) 选小 $\varepsilon_*$。若取等，由 $P_*=0$ 及 (2)，$A=B$，全部活跃形状在固定的逐行逐列规范中相同。反向由张量乘法直接验证。对任意同形 $Y$，以实迹配对取对偶得
$\|Y\|_p^p\ge\sum_I\Lambda_{ij}^{1-p}\|Y_{ij}\|_p^p$，$1/p+1/q=1$，右侧无须给未用槽配权；这不自动等于任意原下界压缩表的 $p$ 次幂。证毕。

