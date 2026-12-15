# R04a：近 $3/2$ 的一致近正交半径；三射线极值的谱比必须退化

**定理。** 给定 $0<\delta\le1$，有 $\epsilon_\delta>0,\ h_\delta>0$，使得对
$$
 \frac32\le p\le\frac32+\epsilon_\delta
$$
及任意相容有限复矩形块的两块行、任意有限列数的矩阵 $T$，记
$C_{\rm orig}=C_p(T)$，$V=J_p(C_{\rm orig})$（奇异值换为 $p-1$ 次幂）。若 $V$ 的两行非零、欧氏长度比在 $[\delta,1/\delta]$ 内，且行余弦 $h\le h_\delta$，则
$$
                      \|T\|_p\ge\|C_{\rm orig}\|_p .             \tag{1}
$$
也可对 $C_{\rm orig}$ 本身作上述两项假设，容许改小阈值。这里不限制列数、块尺寸、秩、斜率、梯度符号和原零槽。

与 [L08o](L08o-open-lower-exponent-window.md) 的区别是先固定真实行比紧集，把**一个正余弦半径**用于整个较小的指数区间；为此容许这个区间的宽度也依赖 $\delta$。不能直接从各固定指数有某个正半径得此结论。本稿核验该证明中主式与真实余差的统一性，经典推导，未 Lean。

**推论。** 凡取 $p\downarrow3/2$ 的 [R04](R04-lower-interior.md) 严格下界全局最坏点序列，且每个均有三条线性无关的原标量列外积，均有
$$
 \frac{\lambda_{\min}(C_{\rm orig}C_{\rm orig}^\top)}
      {\lambda_{\max}(C_{\rm orig}C_{\rm orig}^\top)}\longrightarrow0. \tag{2}
$$
事实上若有子列该比一致离零，按 R04 的归一化，$R=VV^\top=(C_{\rm orig}C_{\rm orig}^\top)^{p-1}$ 的最小谱值亦一致离零。沿此子列 R04 迫 $R_{12}\to0$，则 (1) 矛盾。这个推论仍未排除短行或趋向秩一。

## 1. 统一取紧参数

沿用 L08o 的记号
$$
 q=p/(p-1),\qquad K=2/(q-2),\qquad t=K+1,\qquad
 2\le K\le5/2,\quad 3\le t\le7/2,\quad 14/5\le q\le3 .
$$
以下隐常数允许依赖 $\delta$。归一化 $V$ 的较长行长为一。按 [L13](L13-signed-near-orthogonal.md) §§1–2，令
$$
 (VV^\top)^{1/K}=\begin{pmatrix}A&k\\k&B\end{pmatrix},\qquad
 a=A/B,\qquad H=(VV^\top)_{12}/k.
$$
余弦为零时原表两行列支撑不交，L13 §1 已处理。以下 $h>0$ 足够小。$A,B,H,a$ 在某个固定正紧区间，$k\asymp h$，$H,H_0$ 的相对误差和 [L08g](L08g-resolvent-orthogonal.md) §1 的其他 $O(k^2)$ 估计一致：归一后两谱值都在正紧集，二阶标量矩阵幂在该紧参数集附近关于非对角元有一致到四阶导数界，合流差商取连续值。原表与梯度表两个版本由 $VV^\top=(C_{\rm orig}C_{\rm orig}^\top)^{p-1}$ 转化；在任一版本行比有下界且 $h$ 足够小时，归一后的两谱值均离零，正幂及其反函数的正一阶差商都在正紧集。

更明确地，任取上段两种表之一，令 $G$ 是其 Gram，较长行长归一为一、短行长至少 $\delta$、余弦 $h_G\le1/2$。则
$\lambda(G)\subset I_\delta=[\delta^2/2,2]$（按两对角平方根合同）。在
$I_\delta\times[2/5,2]$ 令 $m,M$ 为 $x^\theta$ 的最小、最大值，$c,C_*$ 为 $\theta x^{\theta-1}$ 的最小、最大值，均严格正且有限。对 $\theta=p-1,1/(p-1),1/K$，有
$
 (G^\theta)_{12}=[\lambda_+,\lambda_-]x^\theta\,G_{12},\qquad
 \frac{c\delta}M h_G\le h_{G^\theta}
 :=\frac{(G^\theta)_{12}}{\sqrt{(G^\theta)_{11}(G^\theta)_{22}}}
 \le\frac{C_*}m h_G .
$
新行比下限可取 $\sqrt{m/M}$。因而 (2) 的反证中 $R_{12}\to0$ 先由 $R_{ii}$ 一致离零给 $h_R\to0$，再给 $h_S\to0$；直接施用于 $V$ 已足够。这里只给紧参数比较常数，不给最终阈值的有效数值。

负槽极小后再固定对偶测试阵的顺序与 L13 §1 完全相同；有符号系数 $\rho_j,z_j,m_j$ 逐列按该文交换行。由 $J_q(V)=C_{\rm orig}\ge0$，
$$
 \sum_j|\rho_j|\lesssim1,\qquad |m_j|\gtrsim k^{-1},\qquad
        m_j z_j=AB/k^2,\qquad \rho_jm_j>0,\qquad
                 -1\le z_j<0\quad(\rho_j<0).
$$
这些常数仅用上述紧集，纯轴列单独作非负项。仍以 $P,Q,C$ 分别表示测试阵两个对角块和交叉块除以 $A,B,k$ 后的结果，不要把 $C$ 当原标量表。置 $X=P^{K/2},Y=Q^{K/2}$。

## 2. 主式统一性

本节给出可用于所有 $a$ 在所选正紧集中的主式常数。沿用 [L08n](L08n-common-negative-disintegration.md) (4) 的 $\mathcal D$，它包含 $\|P^{t/2}-Q^{t/2}\|_2^2$ 和两个星权交叉误差。所有 $b,K_X$ 等取各自实际指数；不比较不同指数的矩阵范数。

**两组净质量均非负。** 按 L13 (4) 保留正质量、配掉同组正负质量，没有组间失衡项。保留部分的两组谐预算误差皆 $O(k^2)$。用 [L08f](L08f-continuous-allocation.md) (1)–(2)（该文已在整个 $2\le K\le3$ 上取一致常数，整数核验为同目录 `check_l08f.py`）及 L08g (6)–(8)。此处 $\nu=(K-1)/2\in[1/2,3/4]$，
$(x^\nu-y^\nu)^2\asymp(x-y)^2(x+y)^{K-3}$ 可由 $x+y=1$ 上双零延拓取一致常数。锚列由保留质量的谐预算及平均选取，交叉权等价、相位换基以及 $K_X,b_Y$ 的双谱比较按 L08o §1 均一致；在 $K=2$ 时 $Q^0=I$，其出现于右侧再乘 $Q^{1/2}$，不需零谱连续的零次幂算子。故 L13 (5) 中除 $\Omega$、$k^{t-2}$ 两项外的主式界成立且一致。

**一组净负。** 沿 [L13f](L13f-net-negative-shorter-row.md) §1，换行令净负为 $-n$，记 $p_0=1+n,\ \sigma_K=nG_K(a)/a^K$。由 L08o (1) 得
$$
 n\sigma_K-O(k^2)\le v_{\rm act}\le n,\qquad
 \sum\pi_j/z_j\le(1+O(k^2))/(aG_K(a)p_0).
$$
这里对 $\sigma_K$ 本身的上界 $1+O(k^2)$ 可直接用该文所引 L13f (2) 的 $n\le a^K/G_K(a)+O(k^2)$。关键是**不**在 $a<1/8$ 或 $a\ge1$ 处转给仅固定指数的最终结论，而将 L08o §§1–4 的中段主式论证用于整个固定正紧集。逐项如下：

* $n$ 充分小时，用 L08o §1 最后一项的 $n=0$ 辅助主式，取 $D^*=X$。不需要用到随 $n\downarrow0$ 可能退化的乘子估计。$n$ 离零、$\sigma_K$ 足够近 $1$ 时，$0\le n-v_{\rm act}\le n(1-\sigma_K)+O(k^2)$ 足够小，用同节的 [L13d](L13d-signed-zero-neighborhood.md) 端区主式。两项均在任一给定正紧行比上核验；L13d (4) 的 $w\to\infty$ 用 $w^{K-1}$ 增长而非要求负质量有统一下限，在真正调用其变差乘子时 $n$ 已离零。
* 余下 $c_\delta\le\sigma_K\le1-c_\delta$。L08n (1) 本来即取任意 $a>0$ 的紧集。$\sigma_2\le\sigma_K$、$Z_2\le Z_K$ 由 $G_K(a)/a^K$ 和 $G_K(a)$ 分别随 $K$ 增大成立，对 $a>1$ 也成立，且 $\sigma_2$ 仍在内紧集。先放大正列 $z_j$ 以消去谐预算 $O(k^2)$，再按 L08o §§2–3 的共同 $s$ 和 $H_K(A_i)=H_2(a_i)$ 选择虚拟参数。$K-\omega_{a,K}\ge1$，且 $A_i,a_i$ 均在正紧集。虚拟组用 L08o §1 的内区估计，那里已分别核对 $A_i\ge1$ 的 L13f 非交换补偿及 $A_i<1$ 的 [L13g](L13g-transposed-saddle-harmonic.md) 转置鞍点、分裂和酉规范。此时多列组的谐门槛可固定大于 $5>K-1$。$1-\sigma_K$ 的下界及统一的 $s$ 使这些主式输入无需用真实列的最小质量。
* L08o (3) 在 $x+y=1$ 上对 $K$ 及 $a$ 求导，小于和大于一的 $a$ 没有区别；$y=0$ 或 $x=0$ 时只用 $z^{K-1}\log z$ 的零端延拓。该文 (4) 故仍为相对 $O_\delta(K-2)$。按该文 §4 先固定谐尾截点，再确定轻尾阈值、重尾截点，最后缩小 $K-2$ 和 $k$；这些截点允许依赖 $\delta$，不依赖 $K,k$、列数或维数。故 L08n (4) 的全部主式常数可统一。还原 $v_{\rm act}$ 及斜率所损 $O_\delta(k^2+K-2)$ 乘的正是该式已控的量。

两种情形均以 $\mathcal E$ 表示含配平项后的主式非负预算。配平按 [L13b](L13b-balanced-signed-window.md) (2) 的代数式，不用该文要求 $K$ 接近 $3$ 的分摊引理。L13 (6) 第一式的 Cauchy 与 $b$ 准三角均一致。对保留正质量、负试探和配平分额分别应用上述界，得到同步规范下
$$
 \mathcal D+\sum_{\rm all}|\rho_j|
       [\,|z_j|K_X(N_j)+b_Y(N_j)\,]\lesssim\mathcal E .          \tag{3}
$$
求和按每列所在组交换记号，并允许同一真实槽出现若干试探分额。式 (3) 在两组净质量非负时即 L13 (7)，在有净负时即 L08n §4 所用求和界；$K_Y(D^*)$ 与 $b_X(D^*)$ 两个权都由前述主式给出。

## 3. 真实迹余差与主槽误差

先在真实测试阵半正定后用 L08g (9)。其中 $1\le t-2\le3/2$ 的谱 Jensen 及 Hölder、Young 的指数都在相应有界范围，Young 吸收使用 $t/(t-2)$ 和 $t/2$，故一致有
$$
                k^{t-2}\|C-Q\|_t^t\lesssim\mathcal E.            \tag{4}
$$
不把该估计用于虚拟组。对 L08g §3 的 $\Omega$，$t=3$ 时为零；$3<t\le7/2$ 时有
$$
                       \Omega\ge-O_\delta(k^2)\,\mathcal E.       \tag{5}
$$
具体地，该文 (11) 的 $\sin(\pi(t-3))/\pi$ 始终是乘子，估计中没有除以它。(14) 第一项低、高端积分缩放后的因子分别是 $1/t,\ 1/(4-t)$；(15) 中取 $x+y=1$ 后，零端至多 $C_\delta\lambda^{t-3}$，无穷端至多 $C_\delta\lambda^{t-5}$，总积分一致有界。故 (13) 的交换子排序、(14) 的两次 Cauchy 及其后 $n\ge2$ 的求和只需固定 $C_\delta k^2<1/2$；微分两次所得 $n^2$ 因子用同一几何级数控制。(16) 的零阶和一次相消对每个 $t$ 精确，合流邻域的导数和两端的齐次界因而一致。对各给定有限输入在其支撑内交换积分及二阶求导时所用的谱隙不进入这些余量常数。结合 (3) 即得 (5)。

最后用 L13 (8)–(9)，令 $D_j\succeq0$ 为真实主槽形状，
$$
                 \mathcal J=\sum_{\rm all}|\rho_j m_j| b_Y(D_j).
$$
按组交换如前。$|m_j|\gtrsim k^{-1}$、$\rho_jm_j>0$ 及 $K_Y(D_j)\gtrsim b_Y(D_j)$ 给一致正的 $\mathcal J$ 系数。主槽误差分三项：
$|m_j|^{-1/2}\lesssim k^{1/2}$，
$k^{-(t-2)/t}|m_j z_j|^{-1/q}\lesssim k^{1/t}$，
以及第三项平方估计的系数
$$
 |m_j|^{-1}+(1+1/|z_j|)^{1/t}|m_j|^{-2/q}
       \lesssim k^{(t-1)/t}.
$$
这只用 $|m_j z_j|=AB/k^2$、(3)–(4) 和同一批双谱、Young 比较。因 $(t-1)/(2t)\ge1/t\ge2/7$，L13 (9) 乘 $|\rho_j|$ 并求和后，损失至多 $C_\delta k^{2/7}(\mathcal E+\mathcal J)$。结合 (5) 和纯轴非负项，充分小的**同一个** $k$ 即使 $\Psi\ge0$。按 L13 §1 固定测试阵上的负试探极大性恢复真实表，得 (1)。

**量词。** 允许按 $\delta$ 同时缩小指数窗与角窗，未获 $\delta\downarrow0$ 时的统一性；(2) 不排除行比本身趋零的极值。
