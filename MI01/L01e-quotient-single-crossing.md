# L01e：商空间公共链与一次变号，连续指数的剩余秩一排除

**范围。** 沿用 [L01a](L01a-common-missing-space.md) 的未正则化下界严格全局极小点，$1<p<2$，$s=p/2$，两行真实支持维数 $m\le n$。假设第二行的全部 $J_{2j}$ 严格正，且有两条不同原斜率 $a_i/b_i$ 的正列。除此以外允许任意条正列和上签列，包括零上槽。记
$$
 w=1/(1-s),\qquad \zeta=w-2>0,\qquad h=\lceil\zeta/2\rceil,\qquad d=\dim\ker Q<m .
$$

**结论。** 若 $w$ 为整数，或者 $m-d=1$，则
$$
 \boxed{\quad n-d\le h(m-d).\quad} \tag{1}
$$
特别地，$m-d=1$ 时 **对任意实指数** $1<p<2$ 均有 $n-d\le h$；即便总 Gram 奇异，也不必要求签列的非零谱都大于某个公共下端点。若另有上签列，由 [L01d](L01d-signed-kernel-chain.md) 还有 $d\le h$，故此时 $m\le h+1,\ n\le2h$。这是必要条件，不是一般下界。以下是经典证明，未 Lean。

## 1. 公共压缩与严格质量缺口

写
$$
 Z=Q^{s-1}=\begin{pmatrix}Z_{11}&K\\K^*&Z_{22}\end{pmatrix},\qquad W=Z^\dagger=Q^{1/w},\qquad
 \ker Q=\{(x,Rx):x\in\mathcal U\},\quad R\mathcal U=\mathcal V .
$$
所有负幂、伪逆都在核上置零。令 $\mathcal H=\operatorname{ran} Q$，$E y=(0,y)$，$C_0=\Pi_{\mathcal H} E$，$P=\Pi_{\mathcal V^\perp}$。对正列置 $P_j=I$，对上签列置 $P_j=P$，故 $P_j$ 是到 $\operatorname{ran} B_j$ 的正交投影。**本稿 $P_j$ 表示下行支持投影，不是 L01c 的上行边际。** 对所有列定义
$$
 \beta_j=\lambda J_{2j} b_j^{1-p}>0,\qquad
 \eta_j=\beta_j^w,\qquad Y_j=\beta_j(B_j B_j^*)^{s-1},\qquad V_j=Y_j^\dagger .
$$
其中 $\lambda=\operatorname{tr}Q^s/\operatorname{tr}S^s<1$。$V_j$ 在 $P_j$ 的像上正定。由 [L02 §2](L02-one-dimensional-lower.md) 的标量 Hermite 估计，
$$
 M=\sum_j\eta_j\le\lambda^w<1 . \tag{2}
$$
这里 $\eta_j=b_j^2(\lambda J_{2j}/b_j)^w$，故与该处权重相同；该标量步骤只需第二行各槽的梯度均正，不用第一行一维。

下槽 Euler 给 $(ZF_j)_2=Y_j B_j$，且 $B_jB_j^*=\eta_j V_j^w$。将 $Q,ZQ,ZQZ$ 的右下块分别求和，有
$$
 C_0^* W^{\zeta+i} C_0
  =\sum_j\eta_j P_j V_j^{\zeta+i}P_j,\qquad i=0,1,2. \tag{3}
$$
相应的无幂差阵为
$$
 D=C_0^*C_0-\sum_j\eta_j P_j,\qquad
 DP=PD=(1-M)P . \tag{4}
$$
因为 $E\mathcal V^\perp\subseteq\mathcal H$。不宣称 $D$ 在整个下行空间正定。

## 2. 一步只损失 $m-d$ 维

对第一条正列取任意 $y$，置 $v=V_1 y$。若
$$
 K v\in\mathcal U, \tag{5}
$$
则同时有
$$
 W C_0 y=C_0 v,\qquad V_j P_j y=P_j v\quad\text{对所有列 }j. \tag{6}
$$
事实上，[L01b](L01b-singular-Schur-inertia.md)、[L01c §1](L01c-common-kernel-chain.md) 给出正列的
$$
 Y_i=Z_{22}-K^* L_i^{-1}K,\qquad K^* L_i^{-1} x=Rx\quad(x\in\mathcal U).
$$
故 $y=Y_1v=Z_{22}v-RKv=Y_i v$。又 $ZEv=Ey+(Kv,RKv)$，最后一项在总核中；乘以 $W$ 即得 (6) 的第一式。

对非零上签块，$L_\sigma\succ0$ 且 $L_\sigma^{-1}K\mathcal V^\perp\subseteq\mathcal U^\perp$，由两槽 Euler 知 $Y_\sigma=Z_{22}-K^*L_\sigma^{-1}K$ 在 $\mathcal V^\perp$ 上成立。在 $\mathcal V$ 上等式也成立：若 $u=Rx$，则 $Ku=-Z_{11}x=-L_\sigma x$，因为签列上块像含于 $\mathcal U^\perp$；又 $Z_{22}u=-K^*x$。从而由 (5)，$P K^*L_\sigma^{-1}K v=0$，得 $Y_\sigma v=P Z_{22}v=P y$。若上签块为零，下槽 Euler 给 $Z_{22}$ 保持 $\mathcal V^\perp$ 且 $Y_\sigma=P Z_{22}$，结论相同。再乘 $V_\sigma$ 就得 (6)。这一步不用零上槽的普通 Euler。

令 $f_k=V_1^k f$。对 $k=1,\ldots,L$ 加条件 $K f_k\in\mathcal U$，每步至多损失 $m-d$ 维。由 (6) 逐次得
$$
 C_0 f_k=W^k C_0 f,\qquad P_j f_k=V_j^k P_j f\qquad (0\le k\le L).
 \tag{7}
$$

**整数指数。** 若 $w$ 为整数且 $n-d>h(m-d)$，取 $L=h$，另要求 $f_h\in\mathcal V^\perp$，再损失至多 $d$ 维，仍可选 $f\ne0$。因 $2h\in\{\zeta,\zeta+1\}$，对 (3) 在 $f$ 上测试 $2h$ 次幂后用 (7)，得到 $\langle f_h,D f_h\rangle=0$，与 (2)、(4) 及 $V_1\succ0$ 矛盾。

## 3. 剩余秩一时的完整链

以下设 $m-d=1$，$\zeta$ 非整数。取 $L=n-1$，至多 $n-1$ 个线性条件，故有 $f\ne0$ 使 (7) 成立。则 $f_0,\ldots,f_{n-1}$ 必线性无关。

否则前若干项张成非零的 $V_1$ 不变子空间，所有落在该子空间的 $y$ 都满足 $K V_1 y\in\mathcal U$：取首次相关下标 $k\le n-1$，只需用 $f_0,\ldots,f_{k-1}$ 检验。选其中 $V_1 u=\rho u$，$u\ne0,\ \rho>0$。由 (6)，$W C_0u=\rho C_0u$，$V_j P_j u=\rho P_j u$。把 (3) 的 $i=0$ 作用在 $u$ 上，得到 $Du=0$，故由 (4) 有 $Pu=0$，即 $u=Rx$，$x\in\mathcal U$ 非零。

对两条异斜率正列，沿用 L01c 的 $X_i,\alpha_i$，即 $X_i=\alpha_i(A_i A_i^*)^{s-1}$，$\alpha_i=\lambda J_{1i}a_i^{1-p}$。L01c 式 (3) 给
$$
 A_i^* X_i x=-B_i^*Y_i u=-\rho^{-1}B_i^*u=\rho^{-1}A_i^* x .
$$
由 $A_i^*$ 单射知 $X_i x=\rho^{-1}x$。现在 $A_i^* x=-B_i^*u$ 两边取范数平方，代入 $A_iA_i^*=\alpha_i^w X_i^{-w}$ 和 $B_iB_i^*=\eta_i V_i^w$，得
$$
 (\alpha_i/\beta_i)^w=\|u\|^2/\|x\|^2 .
$$
这与 L01c 式 (2) 的斜率严格单调性矛盾。故该链为基。

## 4. 一次变号替代公共谱端点

设 $\mu$ 为 $W|_{\mathcal H}$ 在 $C_0f$ 的谱测度，$\nu$ 为各 $V_j|_{\operatorname{ran}P_j}$ 在 $P_jf$ 的谱测度按 $\eta_j$ 加权之和。它们都是支撑在有限多个**严格正数**上的非负测度。设
$$
 d\tau(x)=x^\zeta\,d(\mu-\nu)(x),\qquad \tau_k=\int x^k\,d\tau(x).
$$
对 (3) 用 $f_a,f_b$ 测试，$0\le a,b\le n-1$，由 (7) 得
$$
 \tau_k=0\quad(0\le k\le2n),\qquad
 \int x^{a+b}\,d(\mu-\nu)=\langle f_a,D f_b\rangle . \tag{8}
$$
第一式因为 $a+b+i$ 恰覆盖 $0,\ldots,2n$，第二式直接由 (7) 和 (4)。

令 $\pi(x)$ 为 $W|_{\mathcal H}$ 的特征多项式。它首一，次数 $n+1$，因 $\dim\mathcal H=m+n-d=n+1$。对 $t>0$ 定义 $S_0(t)=\int(x+t)^{-1}d\tau(x)$。将 $\pi(x)^2$ 除以 $x+t$，商首一且次数 $2n+1$，余项为 $\pi(-t)^2$，所以
$$
 \pi(-t)^2 S_0(t)
   =-\tau_{2n+1}-\int\frac{\pi(x)^2 x^\zeta}{x+t}\,d\nu(x).
 \tag{9}
$$
右端非降，且 $\pi(-t)\ne0$。因此 $S_0(t)$ 至多从负转正一次，不可能先正后负。没有假设 $\nu$ 的任一谱点与 $\mu$ 的最小谱值之间的次序。

## 5. 两个连续正矩给出矛盾

反设 $n-d>h$。写 $b=\lfloor\zeta\rfloor$，$\delta=\zeta-b\in(0,1)$，$k=\lfloor\zeta/2\rfloor=h-1$，故 $b=2k$ 或 $2k+1$。对次数至多 $n-1-h$ 的复多项式 $q$，令
$$
 u=V_1^k q(V_1)f,\qquad v=V_1u .
$$
因第 3 节的链为基，$q\mapsto u,v$ 分别单射，且各自的像维数 $n-h>d$。若 $b=2k$，选 $q\ne0$ 使 $u\in\mathcal V^\perp$；若 $b=2k+1$，则选 $q\ne0$ 使 $v\in\mathcal V^\perp$。由 (8)、(4)，
$$
 m_j=\int x^{b+j}|q(x)|^2 d(\mu-\nu)(x)>0,\qquad j=0,1 .
 \tag{10}
$$
具体地，偶数情形分别是 $\langle u,Du\rangle,\langle u,Dv\rangle$，奇数情形是 $\langle u,Dv\rangle,\langle v,Dv\rangle$；交叉项均为 $(1-M)\langle u,V_1u\rangle>0$。所用的两个向量只涉及 $f_0,\ldots,f_{n-1}$。

用 $x^{-\delta}=c_\delta\int_0^\infty t^{-\delta}(x+t)^{-1}\,dt$，其中 $c_\delta>0$ 为归一化常数。对实数 $x$，$|q(x)|^2$ 是多项式 $q(x)\overline{q(\bar x)}$ 的值。因此把 $x^j |q(x)|^2$ 除以 $x+t$，商次数至多 $2n$，由 (8) 该商对 $\tau$ 积分为零。故
$$
 m_j=c_\delta\int_0^\infty t^{-\delta}(-t)^j |q(-t)|^2 S_0(t)\,dt .
$$
交换积分及收敛性由原测度有限、支撑在正轴有限个点和 $0<\delta<1$ 保证；多项式消去逐个固定 $t$ 完成。现在 (10) 要求权 $t^{-\delta}|q(-t)|^2$ 下 $S_0$ 积分严格正，而再乘 $t$ 后积分严格负。这与 (9) 矛盾：若变号在 $t_0>0$，则 $(t-t_0)S_0(t)\ge0$；若无变号更直接。证毕。

**断点。** $m-d>1$ 时单条长度 $n-1$ 的链一般无法由上述维数计数保证，$\pi$ 的次数也大于 $n+1$，所以 (9) 的右端将多出未知的多项式项。不能据此把非整数情形直接推广到任意剩余秩。
