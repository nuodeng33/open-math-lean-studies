# R03a：接近 3 的统一端点；严格极值只余高失配两列

**定理。** 在 [G04](G04-global-extremal-pencils.md) 的固定行输出空间全局上界极大化中，存在绝对常数 $C<\infty,\ \varepsilon>0$，对 $3-\varepsilon<p<3$，若极大值 $\gamma>1$，则：

1. 不能有三条外积线性无关的标量列。特别地，[U43](U43-mass-curvature.md) 的三射线严格全局极值与 [U07](U07-two-column-curvature.md) 的两列 $g=0$ 严格全局极值，在此区间**全部排除**。
2. 每个两列实现，在 U07 的记号下都满足
$$
 \boxed{\qquad (g/w)^2\ \ge\ 1-C(3-p).\qquad} \tag{1}
$$
更强地，U07 §3 若用最优分摊，可将左边换成 $g^2/(\Delta\sum_{w_j>0}w_j/\eta_j)$，其中 $\Delta=\mathcal C(A)-\mathcal C(B)$（**不是** U07 的行列式），$\eta_j=(f_j-k)/\gamma$。特别地，常数与维数、表内最小正项、谱隙无关，但未给出有效数值。

这里没有排除一般的高失配两列。故不能由此宣布上界在某个完整指数区间已经解决；也不是对每个给定三列表都能找一组两列代表保持原矩阵范数。经典推导，未 Lean。

## 1. 统一性检查：短行

第 1–2 节将 [L08k](L08k-dominant-row.md) 定理 A 与 [L09b](L09b-spectral-neighborhood.md) 定理 A 的**上界**阈值取得对高指数 $r\in[5/2,3]$ 一致，后者仍依赖主左奇异向量分量的下限。在这些文稿的原记号中高指数写作 $q$；此处统一用 $r$，置 $s=r/2,\ \alpha=r-2,\ \beta=\alpha/2$。只需公共上界，不用任何含负梯度下界。

先说明 L08k 的逐项常数。$1/2\le\alpha\le1,\ 1/4\le\beta\le1/2$，因此：

* (2) 的形状比较可由 [L08](L08-triangular-stability.md) §2 得到，所有常数一致。具体地中点亏量系数 $2^{1-r}$ 离零，(8) 的分数幂差为常数一的弱主序，(9) 右侧积分用 $\int_0^\infty u^{\beta-1}/(1+u)\,du=\pi/\sin(\pi\beta)$ 控制。$k_S(N)\asymp b_S(N)$ 对正阵由两谱基标量比较：比值齐次归一，两端和中间双零处的商连续正。(3) 的 Hardy 常数至多 $s/(s-1)$，或用上述弱主序。(4) 中 $\lambda_+\ge1,\ \lambda_-\le m^2$，差商分母对 $m\le1/2$ 一致离零；$(1+O(\xi^2))^\beta=1+O(\xi^2)$ 一致。$J_X$ 下界只用 (2)。
* §2 第一个估计的 $K_0/\beta$、中点 Clarkson 常数及两端的幂均在紧范围；两个方向的标量平方比较在 $u+v=1$ 上双零可除、端点有统一界。如含 $v^2/v^\alpha$，用 $2-\alpha\ge1$。解 $K_0\lesssim K_0^{\alpha/r}R^{2/r}+\sqrt{K_0R}$ 时 $2/r$ 一致离零。因 $\ell'_S(H)\lesssim r_0^2R$，其中 $r_0$ 表示原文正交系数，乘 $r_0^{\alpha/2-1}$ 后没有负幂。第二个估计三线的边界是收缩或 (3)；插值指数 $2r/\alpha$ 有界。故 (6) 第二式及 (8) 的小量均可取 $O(m^{\alpha^2/r})P=O(m^{1/10})P$，这里 $P$ 是原文 (5) 的非负总预算。
* §3 的 Gram 切平面没有额外常数；各 Hessian 界用同一 $\beta$ 积分。$K_1$ 余差用 (8)，与 $H_1$ 交叉至多开一次平方根，另有 $O(\xi^{2+\alpha})R_Y$，故 (10) 余量可统一取 $O(m^{1/20})P$。§4 两个 resolvent 的积分系数只需前述积分和 $\int_0^\infty u^\beta/(1+u)^2\,du$。由 (5)、(6)，(12) 后两个误差分别至多常数乘 $m^{(\alpha+\alpha^2/r)/2}P$ 和 $m^{\alpha/2}P$。
* §5 的 (14) 再用同类双谱标量商及 (2)–(3)。其 $r_0^{-\alpha}$ 权已由 $r_0^\alpha$ 消去，剩余项在乘 $m^r$ 后正是 (8)；$r_0=0$ 时直接有 $O(m^\alpha)P$。§6 的均值交叉为 $O(m)P$，(15) 中保留的 $J_X,\ m^2D_*R_b,\ g$ 倍形状控制均有一致正系数（相对 (5) 的对应权）。因此充分小的**同一个** $m_*>0$ 即适用 L08k 定理 A。这里没有用该稿须另调近正交参数的推论 B。

## 2. 统一性检查：主左谱线离轴的近秩一

固定 $\kappa>0$，现在看 [L09](L09-rank-one-uniform-columns.md) 与 L09b A，首奇异值已归一、首左单位向量两分量均 $\ge\kappa$。为消除 L09 §2 中额外的 Hanner 依赖，给出直接锚估计。

沿 L09 的正秩一中心记号，$r_i=u_i^2,\ s_j=v_j^2,\ M_j=C_j C_j^*,\ D_j=\sum_i r_iF(W_{ij})-\operatorname{tr}M_j^s$，此处 $F(N)=\operatorname{tr}|N|^r$。置 $\bar M=\sum s_j M_j$，$\mathfrak D(A,B)=\operatorname{tr}(A^s-B^s-sB^{s-1}(A-B))$。L09 的中心亏量恰为
$$
 \mathcal G_{V_0}=\sum_j s_j[D_j+\mathfrak D(M_j,\bar M)].
$$
$\mathfrak D(A,B)\asymp\|A^{s/2}-B^{s/2}\|_2^2$ 的常数由 [R03](R03-contact-modular-bridge.md) (4) 的同一双谱比较双向一致。选一个中括号不超过平均的锚列，用两行左酉使锚列的形状 $X,Y$ 均正半定；其他各列再独立右酉使第二形状 $Z_j=W_{2j}$ 正半定。锚列 $D_j$ 是 $X^2,Y^2$ 的加权 Jensen 差，故控制 $b_Y(X)$：即两端相对均值的 $\mathfrak D$ 加权和控制 $\|X^s-Y^s\|_2^2$，后者再由两谱比较与 $b_Y(X)$ 等价。所有常数只另依赖 $r_i\ge\kappa^2$。

令 $M_*=(uu^*)\otimes Y^2$，用 L08k 的 $b_Y,k_Y,\ell_Y$。直接展开
$$
 D_j+\mathfrak D(M_j,M_*)=
 r_1 k_Y(W_{1j})+r_2 k_Y(Z_j)
           +s r_1r_2\,\ell_Y(W_{1j}-Z_j). \tag{2}
$$
对锚列，右式至多 $C b_Y(X)$。于是由平方距离三角比较，$\mathfrak D(\bar M,M_*)\lesssim\mathcal G_{V_0}$，再得 (2) 左端加权和 $\lesssim\mathcal G_{V_0}$。每列的 $Z_j\succeq0$ 给 $k_Y(Z_j)\gtrsim b_Y(Z_j)$；又 $\ell_Y(W_{1j}-Y)\le2\ell_Y(W_{1j}-Z_j)+2\ell_Y(Z_j-Y)$，故 (2) 控制两形状的 $b_Y$。这就是带一致常数的 L09 (5)，无需调用 L07。

L09 (6) 直接由 L08 (7) 沿线段积分，因 $|D\otimes Y|^{r-2}\preceq C I\otimes Y^{r-2}$，左权同理；不需要 L06b。(7) 的标量梯度余差按 $|a|=1$ 归一，近切点二阶导一致有界，无穷端 $r-1\le2$，其余区间由紧性；穿零积分 $\int_0^h u^{r-3}\,du=h^{r-2}/(r-2)$ 统一。L09 其余两侧旋转和权扰动只用凸性、Gram 三角、归一表首谱隙及 $\epsilon^{r-2}\le\sqrt\epsilon$。故可统一取该稿的相对宽度。

最后在 L09b A 固定核心阈值 $\eta$，此后常数允许依赖它。记 $\sigma$ 为次奇异值。异常列总平方质量 $m^2\lesssim_\eta\sigma^2$，(6) 中核心变权为 $O(m^{r-2})$，非负异常列的形状控制沿用 (2) 的单正槽论证和 $M_{12}$ 一致正下界。其 (8) 的整包估计也可直接取一致常数：对形状误差块 $H_{ij}=V_{ij}(W_{ij}-Y)$，基点 $A_0=V_E\otimes Y$，
$$
 \mathfrak D((A_0+H)(A_0+H)^*,A_0 A_0^*)
 \le b_{A_0}(A_0+H)
 \lesssim m^{r-2}\sum_{E,i} V_{ij}^2 b_Y(W_{ij}).
$$
右侧由 L08 (7) 积分及 $\|V_E\|_{\rm op}\le m$ 得两个二次权；$F(H)$ 用 Gram 三角后按 $V_{ij}^2/m^2$ 幂平均，$m=0$ 略过。[L08a](L08a-dominant-column.md) (3) 的两系数 $1+\theta,1+\theta^{-1}$ 不含指数，故可先固定小 $\theta$，再让 $\sigma$ 一致小。因而 L09b A 的上界阈值 $\sigma_*(\kappa)>0$ 确实可对 $5/2\le r\le3$ 一致取定。

## 3. 真实标量谱的两端

以下恢复 R02、R03 的记号：$p$ 是高指数，$s=p/2,\ \alpha=s-1,\ q=1+1/\alpha$。假定有一列严格极值，$p\uparrow3$，令 $d=\lambda_{\min}(S)/\lambda_{\max}(S)$，取子列使 $d$ 收敛。§1 排除了短长行比趋零；若 $d\to0$，归一到 $V=C_p(T_{\rm orig})$ 的首奇异值为一，沿子列首左谱向量趋于严格正的单位向量（否则两行范数比趋零），故 §2 排除该子列。于是 $d$ 的极限严格正。

将两行按长度降序，记 $\Delta=\mathcal C(A)-\mathcal C(B)>0$。若有三条独立射线，按 U04 取 $\rho=0$；若考察任一两列实现，按 U07 可取 $\rho=(g/w)^2$，也可取该稿 §3 末给出的非负最小化值除以 $\Delta$。所需的三条比较为
$$
 \mathcal D_s(X)\ge\mathcal D_s(S),\qquad
 \mathcal D_q(A)-\mathcal D_q(B)\le 2\rho\,\Delta,\qquad
 U_\pm(X)<U_\pm(S).                                           \tag{3}
$$
其中 $X=Q/\gamma$，最后一式及 $M$ 的相等见 [R02](R02-compression-potentials.md) (2)。同一非线性极值在两行左 Gram 端满秩并非本节所需。

若 (1) 无法以某个统一常数成立，或有三射线严格极值任意接近 $3$，可取上述序列使
$$
 0\le\rho<1,\qquad \frac{3-p}{1-\rho}\longrightarrow0 .        \tag{4}
$$
若 $S_{12}$ 沿子列离开零，由真实行质量及交叉关系、[R03](R03-contact-modular-bridge.md) §§1–4 的同一计算即得
$$
 |\mathcal D_q(A)-\mathcal D_q(B)-2\Delta|\le C(q-3)\Delta.
$$
此处 R03 推到式 (7) 前没有用到 $\mathcal D_q$ 比较的方向；且 $q-3=2(3-p)/(p-2)$。与 (3)、(4) 矛盾。

## 4. 趋零交叉与两列失配修正

剩下 $S_{12}\to0$。对 [R02](R02-compression-potentials.md) 的两种切势引入
$$
 H_F^\#(x,y)=\frac{H_F(x,y)-\rho(xy^\alpha+yx^\alpha)}{1-\rho},\qquad
 K=H_G-\lambda H_F^\# .
$$
由于
$\sum_{ij}|P_{ij}|^2(x_i x_j^\alpha+x_j x_i^\alpha)=2(M-\mathcal C(A))$，
R02 (3) 中与曲率相关的两项现为
$-\mathcal D_s(X)+\lambda(\mathcal D_q(A)-2\rho\mathcal C(A))/(1-\rho)$；
其余都是 $M$ 的倍数，比较时完全相消。(3) 因此仍给 R02 (4)。在 R02 (5) 的固定一次矩上，第二个 Fourier 密度的相对界仅由 $O(1-2\alpha)$ 改为 $O((1-2\alpha)/(1-\rho))=o(1)$。在任何正紧区间上 $H_F^\#$ 及有限阶导数仍趋于 $xy^{1/2}+yx^{1/2}$，合流差商同理。对 R02 (9) 所需的 $y$ 处于固定正紧区间、$x\ge0$ 任意的增长估计也一致：$H_F^\#=xy^\alpha+yx^\alpha+(H_F-xy^\alpha-yx^\alpha)/(1-\rho)$；括号按 R02 §2 公式至多
$O(1-2\alpha)(xy)^{s/2}$，因为 $\sinh((1-2\alpha)l)/\sinh(\alpha l)$ 在实轴的上界为 $(1-2\alpha)/\alpha$。故 R02 §5 的紧性步骤不受影响。

若 $d$ 的极限 $\ge 9/100$，可在 $d\ge9/100$ 上用 R02 的两个分支；若有子列略低于该阈值但极限恰为阈值，下面第二种论证也适用。事实上只要 $d$ 的极限在 $(0,1)$，因交叉趋零，短行在大谱值上的权 $w$ 趋零。此处按 R02 的 $t=\sqrt d$，在极限点 $0<t<1,\ w=0$，只需负号切势：R02 (12) 的负号系统对任意 $0<t<1$ 均可逆，且由 $D=t^2,\ \Omega=t$ 得
$$
 \mu\,\tfrac32\sqrt D
   =3(1+t)\delta_0\left(\frac{t\Omega^2}{D^2}-1\right)>0
$$
（$\delta_0$ 指 R02 的正系数）。$\lambda,\delta$ 严格正且 (11) 的负号方括号严格正。故沿此子列仍可直接沿用 R02 的紧性与取等论证。若 $d\to1$，两种符号按 R02 原合流论证处理。全部与 (3) 矛盾，定理得证。

**范围重申。** 这里压掉的是能满足上述双曲率比较的严格极值，非一般输入。两列的失配因子接近或超过一时，这一步不能决定原上界；也不能把上界的进展无条件对偶为多列的原下界。
