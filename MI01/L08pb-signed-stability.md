# L08p-b：$p=8/5$ 邻域、紧行比下任意列数和符号的近正交下界

**定理。** 存在一个包含 $8/5$ 的非退化开区间 $I\subset(3/2,2)$，使每个固定 $p\in I$ 和 $0<\delta\le1$ 都有 $\epsilon_{p,\delta}>0$，对任意有限个相容复矩形块构成的两行矩阵 $T$，若
$C_{\rm orig}=(\|T_{ij}\|_p)$ 的两个非零行的欧氏长度比在 $[\delta,\delta^{-1}]$，行余弦不超过 $\epsilon_{p,\delta}$，则
$$
                    \boxed{\ \|T\|_p\ge \|C_{\rm orig}\|_p .\ }
$$
可等价地把此形式的假设施于真梯度表 $V=J_p(C_{\rm orig})$，允许调整长度比常数和角度门槛。**不限制梯度正负号、列数、正列斜率分散或块秩**。$I$ 可独立于 $\delta$ 选取，余弦门槛则依赖 $p,\delta$。经典证明，未 Lean，不作首创声明。此处是 [L08o](L08o-open-lower-exponent-window.md) 之外另一个局部指数窗口；没有主张两窗口重叠或覆盖全部指数。

## 1. 只需补一段固定行比

设 $q=p/(p-1),\ K=2/(q-2),\ t=K+1$，故 $p=2(K+1)/(K+2)$。按 [L13f](L13f-net-negative-shorter-row.md) §1 的记号和取极值顺序，先固定正槽、极小化真实负槽包罚，再固定对偶测试阵。本文不改变这些步骤。对 $V$ 归一化最大行长为一。行余弦零用逐行比较。若两组净质量均非负，已由 [L13](L13-signed-near-orthogonal.md) 和 [L08j](L08j-all-orthogonal.md) 处理。否则换行使 $G$ 组净负，令
$$
 M=(VV^\top)^{1/K}=\begin{pmatrix}A&k\\k&B\end{pmatrix},
 \quad a=A/B,\quad G=G_K(a),\quad b=a^K,\quad
 \omega=aG_K'(a)/G .
$$
此处 $G$ 作数时不指列组。$a\ge1$ 用 L13f。$a\le1/4$ 用 [L13g](L13g-transposed-saddle-harmonic.md) 第一条：由 L13f (2)，$Z=aG(1+n)\le aG+a^{K+1}+O(k^2)$；$K=3$ 时在 $a\le1/4$ 的右侧主项不超过 $85/256<1/2=1/(K-1)$。这是严格余量，由区间 $0\le a\le1/4$ 上联合连续性，$K$ 在 $3$ 的一个绝对邻域仍可先保留余量，再对各 $p,\delta$ 取 $k$ 小。故以下仅需 $1/4\le a\le1$。取此邻域与 [L08p-a](L08pa-quartic-certificate.md) 结论的交的内部，再经 $K\mapsto p$ 得所需 $I$。

沿用 L13f 净负质量 $n>0$、$p_0=1+n$、保留正质量 $p_0\pi_j$ 和参数 $z_j>0$，令
$$
 \sigma=nG/b,\qquad v=n\sigma,\qquad Z=aG p_0,\qquad R_*=(\omega+Kn)/p_0.
$$
若 $n-v_{\rm act}$ 充分小，已有 [L13d](L13d-signed-zero-neighborhood.md)；余下有 $n,\sigma,1-\sigma$ 都离零，$v_{\rm act}\ge v-O(k^2)$，$\sum\pi_j/z_j\le(1+O(k^2))/Z$。在给定 $P,Q,C$ 下先用 $v$，取 L13f (4) 的同一个最优负试探 $D^*$，写
$$
 X=P^{K/2},\quad Y=Q^{K/2},\quad U=(D^*D)^{1/K},\quad
 M_0=\sigma Q+(1-\sigma)U,\quad D M_0=X C .
$$
先令 $P,Q\succ0$；$U$ 可以半正定，下面用到的 [L08p](L08p-moving-tangent.md) (5) 对该变量由连续性适用。

## 2. 改权而不丢掉 Jensen 余量

沿用 L08p 的 $g=G+\sigma b=G p_0,\ h=1+ag=1+Z$，$W_*=G(1+\omega)+(K+\sigma)\sigma b$。另置
$$
 U_*=\sigma(1-\sigma)b,\qquad
 g(1+R_*)=W_*+U_*,\qquad \mu=p_0(1+R_*).
$$
取 L08p-a 的 $r=1/K$ 和 L08p (5) 允许的充分小 $e>0$。以 $Q^{t r}$ 的谱值代入 L08p (3) 得 Schur 映射 $\Xi$；此处 $t r=t\cdot r$ 是乘积，不是迹。映射不依赖 $P$ 的谱值。定义
$$
 Q_1^t=
 \frac{(W_*-e K U_*)Q^t+
       U_*[(1-e)\Xi(U^t)+e t Y U Y]}{g(1+R_*)},\qquad Y_1=Q_1^{K/2}.
 \tag{1}
$$
系数全非负，总和为一；第一项系数离零。$U=Q$ 时 $Q_1=Q$。由保迹性有
$$
 \begin{aligned}
 \mathcal J_e&=\frac{e n(1-\sigma)}t\operatorname{tr}(U^t+KQ^t-tQ^K U),\\
 \mu\operatorname{tr}Q_1^t+t\mathcal J_e
     &=(1+\omega+Kn+v)\operatorname{tr}Q^t+n(1-\sigma)\operatorname{tr}U^t .
 \end{aligned}
 \tag{2}
$$
特别有
$$
  \|Q_1^{t/2}-Q^{t/2}\|_2^2
     \lesssim\|U^{t/2}-Q^{t/2}\|_2^2\lesssim\mathcal J_e .
 \tag{3}
$$
末式由双谱基的幂一阶余差比较，常数允许依赖 $e,n,\sigma$ 的紧界。首式：$\Xi(U^{t/2})^2\preceq\Xi(U^t)$，因相关矩阵有单位向量 Gram 表示，故 $\Xi$ 是等距嵌入后压缩，压缩平方不小于平方压缩。取正平方根，乘 $Q^{t/2}$ 后取迹；用 $\Xi$ 保迹且不改 $Q$ 谱基对角，得到
$$
 \|\Xi(U^t)^{1/2}-Q^{t/2}\|_2^2\le\|U^{t/2}-Q^{t/2}\|_2^2 .
$$
将 (1) 的三个正系数记为 $\lambda_1,\lambda_2,\lambda_3$，以
$[\sqrt{\lambda_1}Q^{t/2},\,\sqrt{\lambda_2}\Xi(U^t)^{1/2},\,\sqrt{\lambda_3}YU^{1/2}]$
及 $U=Q$ 的对应横条比较左绝对值。所需平方距离至多是两个横条 Hilbert–Schmidt 距离平方的两倍（自伴膨胀和绝对值函数的标量 Lipschitz 界）。第三块用
$y^K(\sqrt m-\sqrt y)^2\lesssim(m^{t/2}-y^{t/2})^2$ 在双谱基相加即可。证得 (3)。

## 3. 非交换比较真正进入主式的位置

按 L13f (6) 取相同的谐分裂，入口由 [L13d](L13d-signed-zero-neighborhood.md) §2 的严格 Pick 切线给出，适用于任意固定正紧 $a$。令
$$
 \begin{aligned}
 \ell_x&=Q^{K-1}G_K(ax/Q)/G,\quad
 \mathcal A_x=\ell_x+n x^K M_0^{-1},\quad
 \Delta=|x-Q_1|/(x+Q_1),\\
 d_*&=(1+Z)\left[\frac{(Z-R_*)x^t+(1+R_*)Q_1^t}{1+Z}\right]^{1/t}-Zx,\qquad
 \Lambda=\sum_j\pi_j/d_j(x,Q_1) .
 \end{aligned}
$$
$x>0$ 是 $P$ 的谱值；$d_j$ 用 L13f §2 的逐列公式。沿用 L08p 记号，对每个 $x$ 取
$$
 J=(Q/(a x))^t,\qquad V_{\rm aux}=U^t/(a x)^t .
$$
这里 $V_{\rm aux}$ 是 L08p 中的第二个矩阵，并非真实梯度表。于是 $y=(J/u)^{1/t}=Q/x$，切点 $u(J/u)^r$ 的谱比正是 $Q^{t r}$ 的谱比，故各 $x$ 共用 (1)。有
$$
 \begin{aligned}
  aG x\, Y^{-1}\mathcal A_xY^{-1}
      &=h_0(J)+\mathcal W^{-1},\\
  S_1 &=\frac{Z-R_*+(1+R_*)(Q_1/x)^t}{1+Z},\\
  d_* &=Zx(z S_1^\theta-I),\qquad
  p_0 Y\mathcal A_x^{-1}Y=Zx(h_0(J)+\mathcal W^{-1})^{-1}.
 \end{aligned}\tag{4}
$$
首式由 $G_K(1/\lambda)=\lambda^{1-K}G_K(\lambda)$ 及
$\mathcal W=Y M_0Y/[\sigma(ax)^t]$；第二式由 (1) 和
$w+\rho=(1+R_*)/(1+Z)$、$\rho=U_* /(gh)$ 直接得到。此处保留 $Y$，绝不能在 (4) 的交叉项改成 $Y_1$。

由 (4)、L08p (5)，
$$
 d_*-p_0Y\mathcal A_x^{-1}Y
       \succeq c_* Zx\,\frac{(S_1^\theta-I)^2}{S_1^\theta+I}
       \succeq c_1\Delta^2 d_* .
$$
第二步只比较 $Q_1/x$ 的标量函数：$d_*\asymp x+Q_1$，$S_1^\theta$ 对 $Q_1/x$ 在一处值为一、导数严格正，两端用 (4) 的正系数。谐分裂给
$\Lambda^{-1}\succeq d_*-O(k^2)(x+Q_1)\Delta^2$，故取 $k$ 充分小即有
$$
       \Lambda^{-1}-p_0 Y\mathcal A_x^{-1}Y
             \succeq c_2\Delta^2\Lambda^{-1}.
 \tag{5}
$$
例如可把 $c_1$ 略减，以 $(1-c_2\Delta^2)\Lambda^{-1}$ 从上控制 $(1-c_1\Delta^2)d_*$。这里也不需要 $\mathcal A_x$ 与 $Q_1$ 交换。

## 4. 从主式回到真实表

明确列出改权之后的接口，以免把主式不等式当作原题。L13f (3) 仍以固定的最优 $D$ 计算；L13f (7) 的其余项不变，只是 $\mathcal J$ 换成 (2) 的 $\mathcal J_e$，并采用本文 $Q_1$。这是因为该恒等式只用 $F(X)$ 的系数消去和 (2) 的迹等式；正槽的三线插值以 (1) 的实际 $Q_1$ 为右权。因而本文 (3)、(5) 分别代替 L13f (5)、(8)，且 $M_0,\mathcal A_x$ 未变。

具体地，在 $C_x$ 上配方、对 $d_j$ 作带权方差，得 L13f (9) 的全部余量。用 L13f (10) 的权恒等式和谐分裂余差，控制
$$
 \sum_j\pi_j\left[z_j K_X(N_j)+K_{Y_1}(N_j^*)+
                         \|(N_j-\overline N)Q_1^{1/2}\|_2^2\right]
     \lesssim\mathcal E
$$
（$\mathcal E$ 是 L13f (3)）。在 $z_j$ 离零且总质量离零的列中选锚，同步上行酉使该列正半定。$P$ 随之共轭，$C,\overline N,D$ 左乘同一酉，$U,Q,\Xi,Q_1$ 不变。由本文 (3) 恢复 L13f (11) 的 $P,Q,U$ 幂差和全部正列 $b_Y$ 余差。再按其 (12) 恢复 $\|C-Q\|_*^2+\|C-P\|_*^2$，这里仍用
$M_0\succeq\sigma Q$ 及 $M_0+n x^K\ell_x^{-1}\gtrsim x+Q$，而非假定最小谱有正下界。试探 $D$ 满足原来的 $D M_0=X C$，所以 L13f (14) 的配对不变。上述最终估计不再出现 $\Xi$；对奇异 $P,Q$ 以 $P+\varepsilon I,Q+\varepsilon I$ 逼近，最优 $D$ 连续且酉群紧。无需在 $Q=0$ 的特征空间定义谱比，也不将逼近点当作真实包罚最优点。

在真实的 $R_{\rm test}=\left(\begin{smallmatrix}AP&kC\\kC^*&BQ\end{smallmatrix}\right)\succeq0$ 下，L13f (13) 给 $k^{t-2}\|C-Q\|_t^t\lesssim\mathcal E$。用 (14) 的负试探界（该式号指 L13f）恢复 $v_{\rm act}$，至多损失 $O(k^2)\mathcal E$。配掉部分仍按 [L13b](L13b-balanced-signed-window.md) (2) 保留 $\mathcal P_{\rm pair}$。因此 L13f 最后一段需要的全部输入都已恢复：真实主槽配对亏量至多为
$$
 C k^{1/t}\Big(\mathcal E+\mathcal P_{\rm pair}
                 +\sum_{\rm all}|\rho_j m_j| b_Y(D_j)\Big)
$$
（逐组交换行，$D_j$ 是真实主槽）；迹余差下界对 $t<4,t=4,t>4$ 分别为 $-O(k^2)\mathcal E,0,-O(k^{2/t})\mathcal E$，见 L08g §3、L08e (7)、L08j (2)。固定 $p,\delta$，取实际 $k$ 充分小，所有这些项由同阶非负量吸收；纯轴项非负。故包罚比较成立，由真实 Young 配对得所述下界。

最后 $VV^\top=(C_{\rm orig}C_{\rm orig}^\top)^{p-1}$。两个标量行非零且长度比在正紧集时，归一化后零余弦处为正定对角阵；正矩阵幂和逆幂指数 $1/(p-1)$ 的连续性与紧性即给长度比、充分小余弦两种表述的转换。这一步不扭转前述分组，它始终按 $V$ 而非按 $C_{\rm orig}$ 进行。
