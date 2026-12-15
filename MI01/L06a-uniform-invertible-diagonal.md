# L06a：可逆块对角附近，所有两列扰动的一致邻域

**结论。** 固定 $2<q\le3$，以及任意有限尺寸 $m,n$ 和可逆对角块对 $(A,D)\in GL_m(\mathbb C)\times GL_n(\mathbb C)$ 的紧集 $\mathcal K$。令
$$
 T(t)=\begin{pmatrix}A&tC\\tB&D\end{pmatrix},\quad
 V(t)=\begin{pmatrix}a&tc\\tb&d\end{pmatrix},\quad
 \Delta(t)=\|V(t)\|_q^q-\|T(t)\|_q^q,
$$
其中 $a,b,c,d$ 为各块 Schatten $q$ 范数。存在 $\epsilon=\epsilon(\mathcal K,q)>0$，使**任意** $(A,D)\in\mathcal K$、任意 $\max(b,c)=1$ 的相容 $B,C$，在 $|t|\le\epsilon$ 都有
$$
 \boxed{\qquad \Delta(t)\ \ge\ \tfrac14\,t^2\Delta''(0)\ \ge\ 0 .\qquad} \tag{1}
$$
因此包含整个可逆块对角集合的一个开邻域满足两列上界。除对角起点本身外，邻域内取等仍限 [L06](L06-diagonal-hessian.md) 的公共张量形状。特别是两个对角块具有相同归一化奇异值、交叉块同时逼近取等形状、两条交叉槽相对尺度任意趋零时，本结论仍允许这些变化。

本文证明上界只依赖 L06 及有限维微分。第 4 节的共轭指数下界将带负梯度分支明确列为外部依赖。经典证明，未 Lean。不对维数增长、对角块趋奇异给出统一半径，不推出一般两列命题。

## 1. 只有正定共同形状的邻域需要处理

若 (1) 不成立，取违例序列 $0<|t|\to0$。必要时交换两行同时交换两列，设 $b=1\ge c$。紧性允许取收敛子列。因 $A,D$ 可逆，原矩阵和标量表在 $t$ 近零时均可逆，关于 $t$ 的四阶导数一致有界，故 $\Delta(t)=t^2\Delta''(0)/2+O(t^4)$。由 L06 和违例，极限必有 $\Delta''(0)=0$。因 $A,D$ 均可逆、$B$ 非零，L06 取等分类要求 $m=n$（补零后的归一化谱必须相同），并且极限的 $B$ 也可逆。

对充分靠后的项，作行列酉变换使 $A,D$ 正定，再用第二行和第二列一对互逆酉变换使 $B$ 正定且保持 $D$ 正定。于是
$$
 A=aP^{1/q},\quad D=dR^{1/q},\quad B=S^{1/q}=W,\quad C=cN,\quad
 \operatorname{tr}P=\operatorname{tr}R=\operatorname{tr}S=1,\quad \|N\|_q=1 .
$$
$c=0$ 时可任选 $N$。这里 $P,R,S$ 的谱和 $a,d$ 都落在固定的正紧区间内。以下 $O,\lesssim,\gtrsim$ 只允许依赖这些区间、固定尺寸和 $q$。$\|\cdot\|_2$ 表示 Hilbert–Schmidt 范数。记
$$
 \mathcal D=\Delta''(0)/q,\qquad
 \mathcal E=\|P-S\|_2^2+\|R-S\|_2^2+c\|N-W\|_2^2 .
$$

## 2. 二次项的统一亏量 $\mathcal E\lesssim\mathcal D$

沿用 L06 的 $r=1-2/q,\ L,K,E$ 及切平面。令 $u_i,v_j$ 为 $P,R$ 的特征值，分别选取正交特征基；本节 $W_{ij},N_{ij}$ 均为以 $P$ 的基为输出、$R$ 的基为输入的分量（$B^*=W$）。写
$$
 L_0=L(a,d),\quad K_0=K(a,d),\quad
 H_1=L_0+K_0/c,\quad H_2=L_0+cK_0,\quad
 w_{ij}=\theta u_i+(1-\theta)v_j .
$$
先取 $c>0$；$c=0$ 时仅用第二槽并取极限。设
$$
 M_{ij}=w_{ij}^r\operatorname{diag}(H_1,H_2)
   - E(a u_i^{1/q},d v_j^{1/q}),\qquad
 I_F=1-\sum_{ij}w_{ij}^r|F_{ij}|^2\quad(F=N,W).
$$
L06 的二阶差及插值证明给出全由非负项构成的分解
$$
 \mathcal D=\sum_{ij}z_{ij}^* M_{ij} z_{ij}
           +c^2 H_1 I_N+H_2 I_W,\qquad
 z_{ij}=(cN_{ij},W_{ij})^t . \tag{2}
$$

**谱失配。** 有 $\theta,1-\theta\gtrsim1$，且
$$
 M_{ij}\succeq C_0 (u_i-v_j)^2\operatorname{diag}(H_1,H_2) \tag{3}
$$
对某个一致常数 $C_0>0$。说明一致性的细节：L06 式 (3) 中取 $G^2=\operatorname{diag}(1/H_1,1/H_2)$，令 $\phi(u,v)=\Phi(a^qu,d^qv)$。当 $c\to0$，第一对角权 $c/(cL_0+K_0)\to0$，$\phi$ 连同关于 $u,v$ 的二阶导数连续延伸到 $c=0$ 的单槽函数，因为最大特征值始终简单正（用 L06 §2 的显式根式）。L06 的证明给出 $\partial_u^2\phi<0$ 处处成立：在双曲参数 $x=0$，式 (4) 的第一行仍严格正，第二行非负，按连续性代入即可。切平面为 $w=\theta u+(1-\theta)v$，在 $(v,v)$ 也相切；其两个系数连续且严格正。由正紧区间上的 Taylor 公式，$w-\phi\gtrsim(u-v)^2$，故 $w^r-\phi^r\gtrsim(u-v)^2$。按最大谱值定义即得 (3)。

由 (2)、(3)，
$$
 \sum_{ij}(u_i-v_j)^2|W_{ij}|^2\lesssim \mathcal D,\qquad
 I_W\lesssim\mathcal D. \tag{4}
$$
将 $w_{ij}^r$ 换成 $\theta u_i^r+(1-\theta)v_j^r$ 时，逐项误差至多常数倍 $(u_i-v_j)^2$。故
$$
 \theta(1-\operatorname{tr}P^r S^{1-r})
 +(1-\theta)(1-\operatorname{tr}R^r S^{1-r})\lesssim\mathcal D.
$$
第一项括号至少为正的常数乘 $\|P-S\|_2^2$：在 $P,S$ 各自谱基展开，逐对用
$r u+(1-r)s-u^r s^{1-r}\gtrsim (u-s)^2$
（正紧区间上直接用二阶导），再按基向量内积模平方求和。第二项同理。

**相对方向。** 令 $\lambda_{ij}=c(M_{ij})_{11}$，$K_{ij}=K(a u_i^{1/q},d v_j^{1/q})$。当 $c>0$，由 $M_{ij}\succeq0$ 和 $K_{ij}>0$ 得 $\lambda_{ij}>0$；当 $c\to0$，它连续延拓为 $K_0 w_{ij}^r>0$。故 $\lambda_{ij}\gtrsim1$。在 $u_i=v_j$ 时 $\lambda_{ij}=K_{ij}$，且两者关于 $u_i,v_j$ 的一阶导一致有界，所以
$$
 \left|K_{ij}/\lambda_{ij}-1\right|\lesssim |u_i-v_j| .
$$
对 (2) 首项用二阶半正定阵配方：
$$
 z_{ij}^*M_{ij} z_{ij}
 \ge c\lambda_{ij}\left|N_{ij}-(K_{ij}/\lambda_{ij})W_{ij}\right|^2 .
$$
再用 (4) 即得 $c\|N-W\|_2^2\lesssim\mathcal D$。$c=0$ 不需此项。以上即 $\mathcal E\lesssim\mathcal D$。

## 3. 高阶余项与同一亏量

写
$$
 q^{-1}\Delta(t)=\tfrac12t^2\mathcal D+t^4 F_t(P,R,N)
$$
（其余参数 $a,d,S,c$ 固定）。在 $|t|$ 充分小时，$F_t$ 关于 $P,R,N$ 二阶导一致有界，且每个含 $N$ 的一阶或二阶导都是 $O(c)$。准确地说，先把 $N$ 扩到一个有界球而**保持标量表中 $c$ 不变**，$\mathcal D$ 也取同一标量表和实际矩阵的二阶差，不再要求 $\|N\|_q=1$。$P,R$ 仍限迹一正定阵。此时 $t$ 近零两张表一直可逆，迹幂光滑，偶性保留；对 $t$ 用带积分余项的 Taylor 公式即可得上述一致界。含 $N$ 的导数在 $c=0$ 消失，故有 $O(c)$，不用对奇异的 $N$ 求范数导数。

在 $P=R=S,\ N=W$ 时，$T(t)=V(t)\otimes W$，任意小 $t$ 均取等，而且沿每个保持对应块范数的光滑变动一阶导为零。确实，记 $J_q(X)=(XX^*)^{q/2-1}X$，则 $J_q(V(t)\otimes W)=J_q(V(t))\otimes W^{q-1}$，每块导数与单位形状上 $\operatorname{Re\,tr}W^{q-1}\dot W=0$ 相配。这对 $\mathcal D$、$F_t$ 也逐项成立，由对 $t$ 微分并取差即得。

若 $\|N-W\|_2$ 足够小，可在延拓式中以 $N/\|N\|_q$ 替换 $N$，该映射在一致可逆的 $W$ 附近光滑，含 $N$ 的导数仍为 $O(c)$。在 $(S,S,W)$ 处，替换后的 $F_t$ 的值与沿迹一、归一形状的全部一阶导都为零。沿线段 Taylor 展开并用 $2xy\le x^2+y^2$ 和 $c\le1$，得到
$$
 |F_t(P,R,N)|\lesssim\|P-S\|_2^2+\|R-S\|_2^2+c\|N-W\|_2^2=\mathcal E .
$$
若 $\|N-W\|_2$ 不小于该固定阈值，则先对 $F_t(P,R,W)$ 使用同一估计，再用未归一延拓的 $N$ 导数界：
$$
 |F_t(P,R,N)-F_t(P,R,W)|\lesssim c\|N-W\|_2\lesssim c\|N-W\|_2^2.
$$
因此总有 $|F_t|\lesssim\mathcal E\lesssim\mathcal D$。取 $t$ 充分小得 $q^{-1}\Delta(t)\ge t^2\mathcal D/4$，与第 1 节违例序列矛盾，证明 (1)。

## 4. 同一邻域型结论的下界推论及依赖

固定 $p=q/(q-1)\in[3/2,2)$。对同一类可逆对角紧集，存在 $\epsilon_p>0$，任意 $\max(\|B\|_p,\|C\|_p)\le\epsilon_p$ 均有
$$
 \left\|\begin{pmatrix}A&C\\ B&D\end{pmatrix}\right\|_p
 \ge \left\|\begin{pmatrix}\|A\|_p&\|C\|_p\\\|B\|_p&\|D\|_p\end{pmatrix}\right\|_p .
$$
这里不主张与 (1) 相同的二阶定量式。设原矩阵和表为 $T,V$，$J=(VV^t)^{p/2-1}V$。若 $J$ 具有负槽，直接引用 [Davis 团队的 Signed comparison](https://itsdavis.com/solved-conjectures/results/audenaert-norm-compression/signed/)，该项为**外部定理依赖**，本文未独立复核其全部核证明。其余情形 $J\ge0$，将 $J_{ij}$ 各乘以对应块 Schatten $p$ 范数的单位 $q$ 对偶支撑，得 $Y$；原块为零时可取任意单位支撑。则 $C_q(Y)=J$，$\operatorname{Re\,tr}Y^*T=\|V\|_p^p$。原交叉块趋零时，$Y$ 两对角块一致逼近 $J_p(A),J_p(D)$，仍在一个固定可逆紧集内，交叉块范数一致趋零。这由 $A,D$ 在可逆紧集和 $J$ 的连续性直接得到。故由本稿上界有
$$
 \|V\|_p^p\le\|Y\|_q\|T\|_p\le\|J\|_q\|T\|_p=\|V\|_p^{p-1}\|T\|_p.
$$
正梯度分支不依赖外部 Signed 结论。负梯度分支与本稿结合前后均仅使用两列，不声称三列也有相同归约。
