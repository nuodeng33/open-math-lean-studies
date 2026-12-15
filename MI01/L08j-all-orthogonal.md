# L08j：整个 $2<q\le3$ 的任意列近正交支撑

**主定理。** 固定 $2<q\le3,\ p=q/(q-1)$ 和 $0<\delta\le1$。存在 $\epsilon>0$ 只依赖 $q,\delta$，使每个两行非负实表 $V$，若两行非零、行欧氏长度比在 $[\delta,1/\delta]$、行余弦 $h\le\epsilon$，则有
$$
 \boxed{\qquad
 \|T\|_q^q\le\sum_I\Lambda_{ij}\|T_{ij}\|_q^q,\qquad
 \|W\|_p^p\ge\sum_I\Lambda_{ij}^{1-p}\|W_{ij}\|_p^p .
 \qquad}\tag{1}
$$
这里 $J_q(V)=(VV^\top)^{q/2-1}V,\ I=\{(i,j):V_{ij}>0\},\
\Lambda_{ij}=J_q(V)_{ij}/V_{ij}^{q-1}>0$（在 $I$ 上）。$T,W$ 是任意相容有限复矩形块表，$T$ 在 $I$ 外为零，$W$ 不受此限制。$h>0$ 时上界取等恰为补零和逐块行列酉变换后的 $V\otimes Y$。取 $V=C_q(T)$ 就给原上界。这里**不限制块尺寸、列数、秩、纯轴、单列质量或任一列的斜率**。

**带符号推论。** [L13](L13-signed-near-orthogonal.md) 的原下界定理也可将指数扩成每个固定 $3/2\le p<2$，保留其条件 (1) 及对真梯度两行的要求。该推论不是从 (1) 的定权对偶直接得出；仍须使用 L13 的负槽极小与符号归约。

这两个近正交结果不代表已处理远离直角、行长比无界或低指任意跨组负质量的情况。本稿不声称在 $q\downarrow2$ 时宽度统一。经典证明，采用 [L08h 的标量分摊](L08h-harmonic-splitting.md)、[L08i 的无维复盘估计](L08i-weighted-analytic-jets.md) 和 [Heinävaara 的两维等距嵌入](https://arxiv.org/html/2310.03227v1)（Corollary 1.5，或直接用 Hermitian 的 Theorem 1.4）。未 Lean，不主张首创。

## 1. 要补的恰是一项迹余差

$8/3\le q\le3$ 已证于 [L08g](L08g-resolvent-orthogonal.md) 和 L13。以下
$$
       K=2/(q-2)>3,\qquad t=K+1>4,\qquad \nu=(t-2)/2.
$$
将 $V$ 归一使两行长度 $a,d$ 的较大者为一。$h=0$ 用逐行比较。$h>0$ 时仍写
$$
 M=\begin{pmatrix}A&k\\k&B\end{pmatrix}=(VV^\top)^{1/K},\quad
 A,B\asymp1,\quad k\asymp h>0,\quad H=(VV^\top)_{12}/k,\quad H_0=[A,B]u^K .
$$
$[x,y]u^K$ 是 $u\mapsto u^K$ 的一阶差商。沿用 L08g 的
$$
 \omega_X=A\partial_A H_0/H_0,\quad \omega_Y=B\partial_B H_0/H_0,\quad
 U=(a^2-A^K)/k^2,\qquad V'=(d^2-B^K)/k^2.
$$
隐常数只依赖 $q,\delta$。对任意同阶矩阵 $P,Q,C$，其中
$$
 R=\begin{pmatrix}AP&k C\\k C^*&BQ\end{pmatrix}\succeq0,\qquad
 J=\operatorname{diag}(AP,BQ),
$$
用 $x,e_x$ 和 $y,f_y$ 表示 $P,Q$ 两谱基，$C_{xy}=\langle e_x,C f_y\rangle$，重谱按基向量计重。定义
$$
 \begin{aligned}
 L(x,y)&=[Ax,By]u^K,\qquad \mathcal Q(C)=\sum_{x,y}L(x,y)|C_{xy}|^2,\qquad
 \|D\|_*^2=\sum_{x,y}(x+y)^{t-2}|D_{xy}|^2,\\
 \mathfrak E&=\|P^{t/2}-Q^{t/2}\|_2^2+\|C-Q\|_*^2+k^{t-2}\|C-Q\|_t^t,\\
 \phi(S)&=\operatorname{tr}S^t/t,\qquad \mathcal R=
                   (\phi(R)-\phi(J))/k^2-\mathcal Q(C),\\
 H\Omega&=\mathcal R-\xi\mathcal Q(C)-a_1\operatorname{tr}P^t-b_1\operatorname{tr}Q^t,\\
 \xi&=(H-H_0)/H_0,\quad a_1=(AU-H\omega_X)/t,\quad
 b_1=(BV'-H\omega_Y)/t .
 \end{aligned}
$$
$\xi,a_1,b_1=O(k^2)$，由标量 $M^K$ 在正紧谱上的偶、奇展开（L08g §1）。我们证明
$$
                     \boxed{\quad \Omega\ge -O(k^{2/t})\mathfrak E .\quad}\tag{2}
$$
L08g 对 $3<t<4$ 的正 resolvent 级数在这里不再适用。改为先将标称交叉块作复变量，用带权解析估计取出所有低阶项；真正的交叉偏差则只作单个实方向上的三阶下界。下面先取 $P,Q\succ0$，最后用连续性去掉条件。

## 2. 两个解析族与相对尺度

记
$$
 C_0=P^{1/2}Q^{1/2},\qquad D=C-C_0,\qquad
 \widehat L=\begin{pmatrix}0&L\\ L^*&0\end{pmatrix},\quad
 \sigma=k^{(t-2)/t},\qquad N=\mathfrak E^{1/t}.
$$
$\widehat L$ 仅用于与复变量无关的固定矩阵。令
$$
 \begin{aligned}
 M(\zeta)&=\begin{pmatrix}A&\zeta\\\zeta&B\end{pmatrix},\\
 S(\zeta)&=J+\zeta\widehat C_0,\qquad B(\zeta)=M(\zeta)\otimes Q,\qquad
 H_*(\zeta)=S(\zeta)-B(\zeta),\\
 S_\lambda(\zeta)&=B(\zeta)+\lambda H_*(\zeta)\qquad(0\le\lambda\le1).
 \end{aligned}
$$
$B(\zeta)$ 与无自变量的标量 $B$ 不同。$S$ 是 $M(\zeta)\otimes I$ 以 $\operatorname{diag}(\sqrt P,\sqrt Q)$ 作合同，因此这些族在某个固定盘内都符合 L08i 的假设，包括全部 $S_\lambda$。下文总在 L08i 缩小后的固定盘上，除特别说明。$W_b$ 同 L08i，表示 $\|X^b D\|_p+\|D X^b\|_p$。

先列基本尺度：
$$
 \begin{aligned}
 &\|H_*\|_t\lesssim N,\qquad W_\nu(B(\zeta),H_*;2)\lesssim N^{t/2},\\
 &\|\widehat D\|_t\lesssim\sigma^{-1}N,\quad
 W_\nu(J,\widehat D;2)\lesssim N^{t/2},\quad
 W_\nu(B(\zeta),\widehat D;2)\lesssim \sigma^{-1} N^{t/2} .
 \end{aligned}\tag{3}
$$
详证如下。由两谱基标量比较及 Schatten 幂中点 Clarkson，如 L08g (3)，
$$
 \begin{aligned}
 &\|P-Q\|_t\lesssim N,\quad
   \|P^\nu-Q^\nu\|_{t/\nu}\lesssim N^\nu,\quad
   \|P^{1/2}-Q^{1/2}\|_{2t}\lesssim N^{1/2},\\
 &\sum_{x,y}(x-y)^2(x+y)^{t-2}|\langle e_x,f_y\rangle|^2\asymp
                 \|P^{t/2}-Q^{t/2}\|_2^2 .
 \end{aligned}
$$
第一行分别对 $P^b,Q^b$ 用指数 $t/b\ge2$，$b=1,\nu,1/2$。记 $L_0=\sqrt P-\sqrt Q$，则 $\|L_0 Q^{(t-1)/2}\|_2\lesssim N^{t/2}$ 由第二行立即得到。三线插值 $\|L_0 Q^\alpha\|_p$，在 $\alpha=0,(t-1)/2$ 的边界指数分别为 $2t,2$，得
$\|C_0-Q\|_t=\|L_0 Q^{1/2}\|_t\lesssim N$。
同时
$$
 \|(C_0-Q)Q^\nu\|_2+\|Q^\nu(C_0-Q)\|_2+\|P^\nu(C_0-Q)\|_2\lesssim N^{t/2}.
$$
第一项就是刚才的加权界；第二项在 $Q^\nu L_0 Q^{1/2}$ 中把两个 $Q$ 的权移到各一边用三线和 $L_0=L_0^*$；第三项由 $P^\nu-Q^\nu$ 的界与 Hölder。$P-Q$ 的两侧 $Q^\nu$ 权同样由双谱基比较。因 $B(\zeta)^\nu=M(\zeta)^\nu\otimes Q^\nu$ 且标量二阶因子有界，(3) 首行成立。

(3) 第二行的前两界用 $\mathfrak E$ 的定义及
$\|L\|_*^2\asymp\|P^\nu L\|_2^2+\|LQ^\nu\|_2^2$。把 $P^\nu D$ 改成 $Q^\nu D$ 时额外代价至多
$\|P^\nu-Q^\nu\|_{t/\nu}\|D\|_t\lesssim \sigma^{-1}N^{t/2}$，故最后一界也成立。

由 L08i (2) 用于 $S_\lambda,B(\zeta)$ 得
$$
 \|S_\lambda^\nu-B(\zeta)^\nu\|_{t/\nu}\lesssim N^\nu,\quad
 W_\nu(S_\lambda,H_*;2)\lesssim N^{t/2},\qquad
 W_\nu(S_\lambda,\widehat D;2)\lesssim \sigma^{-1}N^{t/2} .
 \tag{4}
$$
第二式由第一式及 (3) 直接得，包括 $\lambda=0$ 时；末式同理。特别对 $S=S_1$，$S(0)=J$，对解析函数 $S(\zeta)^\nu\widehat D,\ \widehat D S(\zeta)^\nu$ 用 Cauchy 估计及 (3) 在零点的更好界可得
$$
           W_\nu(S(\zeta),\widehat D;2)\lesssim N^{t/2}
                          \qquad (|\zeta|\le c\,\sigma),\tag{5}
$$
$c>0$ 为固定小常数。即从零点的变化至多 $O(|\zeta|\sigma^{-1}N^{t/2})$。这一**收缩盘**只用于下文三次项。

## 3. 从二阶到三阶，只保留带相对误差的下界

以下将 $B(\zeta)$ 暂记为 $\mathbb B$。设
$$
 \begin{aligned}
 \Lambda(\zeta)&=\phi(\mathbb B)+D\phi_{\mathbb B}[H_*(\zeta)+\zeta\widehat D],\\
 B_0(\zeta)&=\phi(S)-\phi(\mathbb B)-D\phi_{\mathbb B}[H_*],\\
 B_1(\zeta)&=(D\phi_S-D\phi_{\mathbb B})[\widehat D],\\
 B_2(\zeta)&=D^2\phi_S[\widehat D,\widehat D]/2,\qquad
 B_3(\zeta)=D^3\phi_S[\widehat D,\widehat D,\widehat D]/6 .
 \end{aligned}
$$
$\Lambda(\zeta)$ 是本节的解析标量，不是 (1) 的定权。由以 $\operatorname{diag}(I,-I)$ 作相似变换，$\Lambda$ 为偶函数，$B_j$ 有与 $j$ 相同的奇偶性。以下界都指复模：
$$
 \begin{aligned}
 &|B_0|\lesssim\mathfrak E,\quad
 |B_1|\lesssim\sigma^{-1}\mathfrak E,\quad
 |B_2|\lesssim\sigma^{-2}\mathfrak E
                       &&\text{在固定盘上},\\
 &|B_3|\lesssim k^{-1}\mathfrak E&&\text{在 }|\zeta|\le c\sigma .
 \end{aligned}\tag{6}
$$
前三项由 L08i (1) 的二阶估计及 (4)，其中前两项沿 $S_\lambda$ 积分，两个增量分别取 $(H_*,H_*)$ 及 $(H_*,\widehat D)$。对第四项，在收缩盘由 L08i (1) 及 (3)、(5)，
$$
 \begin{aligned}
 W_\beta(S,\widehat D;q)
   &\lesssim (N^{t/2})^{(t-3)/(t-2)}
                       (\sigma^{-1}N)^{1/(t-2)}
      =k^{-1/t}N^{(t-1)/2},\qquad \beta=(t-3)/2,\\
 |B_3|&\lesssim k^{-2/t}N^{t-1}\sigma^{-1}N=k^{-1}\mathfrak E .
 \end{aligned}
$$
因为 $k/\sigma=k^{2/t}$，小 $k$ 时实点 $k$ 在收缩盘半径的一半以内。

记 $[\zeta^j]$ 为幂级数取系数。对实方向的 $k\widehat D$，有
$$
 \phi(R)\ \ge\ \Lambda(k)+B_0(k)+kB_1(k)+k^2 B_2(k)+k^3B_3(k).
 \tag{7}
$$
事实上 $R=S(k)+k\widehat D$，右侧就是在 $S(k)\succ0$ 处沿 $\widehat D$ 的三阶 Taylor 多项式。按 Heinävaara 的两维嵌入，对固定这一对 Hermitian 矩阵，沿整条实直线 $\operatorname{tr}|S(k)+u\widehat D|^t/t$ 是实标量 $|a+ub|^t/t$ 的正测度积分。因 $t>4$，标量四阶导非负，故三阶 Taylor 给全局下界。各项可积由 Hölder，导数在零点与正幂的解析导数相同；在实际终点 $R\succeq0$，故 (7) 成立。并不把不同复参数处的嵌入视作同一嵌入。

另一方面在零点附近，$\phi(J+\zeta\widehat C)=\phi(S(\zeta)+\zeta\widehat D)$ 的常数及二次系数，等于 $\Lambda+B_0+\zeta B_1+\zeta^2 B_2$ 的相应系数。这是有限维解析 Taylor 的系数恒等式，不用给 $J+\zeta\widehat C$ 统一的解析半径。其常数为 $\phi(J)$，二次系数为 $\mathcal Q(C)$，由迹 Hessian 的两谱基公式。按奇偶性、(6) 及 Cauchy 估计，$B_0,k B_1,k^2B_2$ 在实点 $k$ 处扣掉至二次的总次数项后，误差分别至多
$$
           O(k^4)\mathfrak E,\qquad O(k^4/\sigma)\mathfrak E,
                \qquad O(k^4/\sigma^2)\mathfrak E .
$$
三次项 $k^3 B_3(k)$ 因 $B_3(0)=0$，在收缩盘用 Cauchy 得
$O(k^3 k^{-1} k/\sigma)\mathfrak E=O(k^{2+2/t})\mathfrak E$。代入 (7) 后得到
$$
 \mathcal R\ge
           \frac{\Lambda(k)-\Lambda(0)-k^2[\zeta^2]\Lambda}{k^2}
                            -O(k^{2/t})\mathfrak E .\tag{8}
$$

## 4. 取出调整项，回到主式

令
$$
 \mathcal T=\xi\mathcal Q(C)+a_1\operatorname{tr}P^t+b_1\operatorname{tr}Q^t.
$$
证明 (8) 的分式与 $\mathcal T$ 相差 $O(k^2)\mathfrak E$。缩写
$$
 R_0=\operatorname{tr}Q^t,\qquad
 R_1=\operatorname{tr}Q^{t-1}(P-Q),\qquad
 R_2=\operatorname{Re\,tr} Q^{t-1}(C-Q).
$$
由 $\mathbb B=M(\zeta)\otimes Q$ 立即有
$$
 \Lambda(\zeta)=\phi(M(\zeta))R_0+
       A(M(\zeta)^K)_{11}R_1+2\zeta(M(\zeta)^K)_{12}R_2.
$$
因此所述分式的三个系数分别为
$$
 \frac{\phi(M)-\phi(M(0))}{k^2}-H_0,\qquad
 AU-H_0\omega_X,\qquad 2(H-H_0).
 \tag{9}
$$
第一系数等于 $\xi H_0+a_1+b_1$，只需代入
$\operatorname{tr}M^t=A a^2+B d^2+2k^2 H$ 及 $\omega_X+\omega_Y=t-2$。第二系数为 $\xi H_0\omega_X+t a_1$，第三为 $2\xi H_0$。

在原矩阵上，有
$$
 \operatorname{tr}P^t=R_0+tR_1+O(\mathfrak E),\qquad
 \mathcal Q(C)=H_0(R_0+\omega_X R_1+2R_2)+O(\mathfrak E).
 \tag{10}
$$
第一式是双谱基的一阶差商余量。为见第二式，写
$C_{xy}=y\langle e_x,f_y\rangle+(C-Q)_{xy}$。
纯二次余项由 $\|C-Q\|_*^2$ 控制。交叉项中把 $L(x,y)$ 换成 $H_0y^{t-2}$，代价由
$$
 |L(x,y)-H_0y^{t-2}|\lesssim |x-y|(x+y)^{t-3}
$$
和加权 Cauchy–Schwarz 控制于 $O(\mathfrak E)$。纯重叠项用
$$
 |L(x,y)-H_0y^{t-2}-H_0\omega_X y^{t-3}(x-y)|
                    \lesssim (x-y)^2(x+y)^{t-4}.
$$
这些标量界由 $L=\int_0^1 K((1-u)Ax+uBy)^{K-1}du$ 微分，$t>4$ 包含单零端点。故得 (10)。因 $\xi,a_1,b_1=O(k^2)$，(9)、(10) 证实所求比较，(8) 即给 (2)。

若 $P,Q$ 奇异，将它们同时加 $\epsilon I$，保持 $C$ 不动。$R$ 仍正半定，(2) 每个量都连续（$\mathcal Q$ 与星号平方可对交换的左右乘算子作连续函数演算），且常数未用任一最小正谱值。取极限得一般情形。

## 5. 接回上下界

为明确大指数时的逻辑接口，依次说明哪些输入可直接沿用。

1. L08g §§1–2 采用同一个 $R$、$X=P^{K/2},Y=Q^{K/2}$ 和主式 $\mathcal E$。将原标量分摊换成 L08h (1)–(3)。两组谐预算仍是 L08g §1 的 $\sum_E\rho_j/z_j\le d^2/(AH)$ 和 $\sum_G\rho_j/z_j\le a^2/(BH)$，因此精确满足 L08h 在参数 $A/B$ 处的假设，误差 $O(k^2)$。L08g (6) 的配方使用 $(z_j-r_j)K_X+(1+r_j)K_Y$，故允许 L08h 的 $r_j$ 略负。仍有
$$
 \mathcal E\gtrsim \sum_j\rho_j T_j'+\|P^\nu C-CQ^\nu\|_2^2 .
$$
轴上和失秩情形同样由 L08h 的分母与余项估计覆盖。
2. L08g (7)–(9) 的锚列、两谱基权和半正定性证明完全使用 $t\ge3$、$q>2$：其中 $t-2\ge1$ 使谱 Jensen 方向正确，$K/2=\nu+1/2$，$(x^\nu-y^\nu)^2\asymp(x-y)^2(x+y)^{K-3}$。相同的双谱基比较、一阶余差准三角仍成立，故在该锚规范下 $\mathfrak E\lesssim\mathcal E$。式 (2) 遂给 $\Omega\ge-O(k^{2/t})\mathcal E$。
3. L08g §4 的主槽估计 (17) 仍成立；Hölder 用 $1/t+2/q=1$，$m_j z_j=AB/k^2$，及 $(t-1)/(2t)\ge1/t$。故真实目标仍至少是 $\mathcal E$、纯轴余差、主槽加权余差之和的某一正倍。按 L08g §4 相同的对偶和取等论证得到 (1)。
4. 对 L13 的低指条件，先在原始有符号 $V=J_p(C_{\rm orig})$ 上按 L13 (2)–(4) 固定测试阵、配掉同组正负，只把剩余正质量 $\widehat\rho$ 交给 L08h。这只用 $\sum\widehat\rho=1$ 和同样的两条谐预算。故上面第 1、2 步同样给 $\mathfrak E\lesssim\mathcal E_0$，从而 L13 (5) 的 $\Omega$ 下界改成 $-O(k^{2/t})\mathcal E_0$。L13 (6) 的首阶抵消只用 $K=t-1,\ Y=Q^\nu Q^{1/2}$，(9) 的主槽估计同第 3 步。先取小的组间失衡上限，再取小 $k$ 即可吸收，故带符号推论成立。

这给完整的近正交谱余差推导，未将两列的对偶等价性外推到三列，也未将局部邻域当作全局解。

