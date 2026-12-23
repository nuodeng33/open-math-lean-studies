# MF-01 与 P0、P1 的证明笔记

记 $P_M=\mathbb R^{(2M+1)(M+2)}$，$p_z$ 为权重 $z\in P_M$ 的输出。令

$$
\mathcal E_\delta(p)=\max_{\delta\le x\le 1}
  \max\{|p(x)-1|,\ |p(-x)+1|\},\qquad
E_M(\delta)=\inf_z\mathcal E_\delta(p_z).
$$

当 $0<\delta<1$ 时，这与 [MF-01 的原始程序、双区间和最坏误差](../SignBudget/Lean/SignBudget/Statement.lean) 完全吻合。在 $\delta=0$ 处保留正负两侧的极限测试。这个约定与单独给 $\operatorname{sgn}(0)$ 赋值无关。

## 1. 谁先选择什么

| 问题 | 预先固定 | 见到间隙后可变 |
|---|---|---|
| 图能否表达全部候选 | 预算 $M$，每门可读取全部已有寄存器 | 实权重，可以为零 |
| 能否固定一个分量 | 原始计算数据、输出映射、某个稳健或稳定分量 | 分量内的参数 |
| 能否固定一个程序 | 整组权重 | 无 |
| 最优选择是否连续 | 一条随 $\delta$ 连续变化的权重函数 | 对该函数求值 |

P0、P1 定义中的相对开放性要求附近可达输出能够在附近实现。它不要求所有目标有全局连续的参数选择。本文以 [P0](https://github.com/nuodeng33/open-math-lean-studies/blob/33b417a6821d34a284b3c8b116e5612eaff7d356/StructureCompetition/INTRINSIC.md) 和 [P1](https://github.com/nuodeng33/open-math-lean-studies/blob/33b417a6821d34a284b3c8b116e5612eaff7d356/StructureCompetition/STABLE-CORE.md) 的定义为准。

一张固定的接线图有 $M$ 个非标量乘法槽。每个槽的两个操作数是此前寄存器的实线性组合。最后一行选择读出，未用位置可以补零。[原始编译器](../SignBudget/Lean/SignBudget/Compiler.lean) 的双向引理给出

$$
\{p_z:z\in P_M\}=\{p:\operatorname{Feasible}(M,p)\}.
$$

选择一个程序时，某些边上的系数可以恰好为零。若要求每条边保持非零，或预先限定每一行的稀疏支撑，就额外限制了原模型。通过 [program_coeff](Lean/SignCompetition/Circuit.lean)，每个输出系数都是权重的多项式。因而上式同时给出了固定拓扑和连续参数化。它没有把所有权重识别为同一个计算数据点。

## 2. 固定绝对误差的极小极大问题

令 $D\subset(0,1)$ 非空，$a=\inf D$，$A\subseteq P_M$ 为任意非空权重族，定义 $v_A(t)=\inf_{z\in A}\mathcal E_t(p_z)$。固定任意权重，误差随 $t$ 增大单调不增。这立即得到

$$
 \sup_{\delta\in D}v_A(\delta)
 \ \le\ \inf_{z\in A}\sup_{\delta\in D}\mathcal E_\delta(p_z)
 \ \le\ v_A(a).
$$

当 $a$ 不属于 $D$ 时，第一项与最后一项相等需要统一控制，逐个多项式的连续性不足以交换下确界。令 $r>\sup_D v_A$，取 $r<s<\eta$。由 [Stretch.expand_fits](../SignBudget/Lean/SignBudget/Stretch.lean)，若 $\delta\in D$ 且 $\mathcal E_\delta(p_z)\le s$，则

$$
 \mathcal E_a(p_z)\le
 \left(\frac{1-a}{1-\delta}\right)^{2(2^M)^2}s .
$$

这个因子与权重无关。在 $D$ 内选取充分靠近 $a$ 的 $\delta$，右端小于 $\eta$。再在 $A$ 内选取该间隙处误差小于 $s$ 的权重，这组权重在所有 $\delta'\in D$ 上都能达到误差 $\eta$。令 $\eta$ 下降到 $\sup_D v_A$ 得

$$
 \sup_{\delta\in D}v_A(\delta)
 =\inf_{z\in A}\sup_{\delta\in D}\mathcal E_\delta(p_z)
 =v_A(a).
$$

[freeze、minimax 和 original_minimax](Lean/SignCompetition/Gaps.lean) 的证明允许 $A$ 非闭、非紧以及无界。当 $a=0$，在 $x=0$ 的两侧测试给出 $v_A(0)\ge1$。在全模型中，零多项式达到 $1$。于是即使每个 $\delta$ 重新调权，也没有任何有限 $M$ 可以在整个开区间统一达到误差 $\varepsilon<1$。[budget_set 和 no_uniform_budget](Lean/SignCompetition/Budget.lean) 分别说明逐点可行的门数集合原样保留，以及统一有限预算的限制。

## 3. 在原误差上调用 P0 和 P1

令

$$
 V_a(p)(x)=(p(x),p(-x)),\qquad g_a(x)=(1,-1),\qquad x\in[a,1].
$$

采用连续函数的上确界范数和 $\mathbb R^2$ 的最大范数，则
$\|V_a(p)-g_a\|=\mathcal E_a(p)$。使用单项式的像和 $g_a$ 张成的有限维子空间，继承同一范数。[Ambient](Lean/SignCompetition/Ambient.lean) 证明子空间包含是闭嵌入，保持每一个 Glaeser 步骤、稳健域和稳定核。对 $0\le a<1$，知道整个非退化区间上的多项式就确定全部系数。这里的插值只用于逆映射，计算误差始终使用整段区间。

给定输出 $f$ 及其闭像 $L$，$R_f$ 为相对 $L$ 逐点开放的点集的内部。$M_f$ 为使限制映射向 $L$ 开放的最大子集。P0 以 $R_f$ 的连通分量为策略，P1 以 $M_f$ 的连通分量刻画所有连续满射表示下的最小菜单误差。

第 2 节已经证明，对任意冻结的参数族，先选一个固定程序的最坏误差与逐间隙调参的最坏误差都精确等于 $a$ 处的下确界。因此这里可使用 $\{g_a\}$ 作为测试集。在这个单点上，每个有限菜单都能选出达到其菜单误差的成员。再调用 P0 的 `tendsto_W_atTop`，即使族无限也有 $W_j=W_\infty$，$j\ge1$。单点等式本身不能证明一个固定分量同时达到所有逐点下确界。

[Algebra](Lean/SignCompetition/Algebra.lean) 与 [Geometry](Lean/SignCompetition/Geometry.lean) 把编译器接入 `RealProjection.PMap`。由半代数版本的 P0 定理，稳健分量有限，闭输出覆盖整个可达闭包。P1 因而有非空稳定核和稠密的稳定输出。[all_minima](Lean/SignCompetition/Presentations.lean) 用 `SemiGeometry.simultaneous_minimum` 证明

$$
 \min_q W_j^R(f_aq,\{g_a\})
 =\min_q W_j^M(f_aq,\{g_a\})
 = E_M(a)=\sup_{\delta\in D}E_M(\delta).
$$

这里 $f_a(z)=V_a(p_z)$，两个最小值均取遍原始权重的连续半代数满射表示，且有同一个达到最小值的表示。利用 `theorem1_strict_advantage_iff`，[no_intrinsic_advantage](Lean/SignCompetition/Presentations.lean) 进一步否定了“每个连续满射表示都保留严格优势”。此处沿用 P1 对上层稳健域非空的约定。没有把任意连续满射的误差都断言为相等。

在另一个更直接的验证中，始终用 $f_0$ 产生分量，固定整个 $[-1,1]$，不让分量取决于某个当前输入的间隙。对任意连续半代数表示 $q$，P0 的有限闭覆盖保证每个可行程序可以由其中一个稳健分量的输出一致逼近。将全区间误差限制到较小测试域不会放大这种近似误差。各分量只有有限个，因此在 $a$ 处某个分量的下确界等于 $E_M(a)$。再用 P1 的 `robustComponent_maps_into_stableCore`，该分量的所有权重投影都落在一个原始稳定分量里。[uniform_branch](Lean/SignCompetition/Selection.lean) 就这样在选择误差余量和个别 $\delta$ 之前固定了分量。这里分量可以依赖 $D$。

## 4. 直接吸收三条准备路线

[Concrete](../SignBudget/Lean/SignBudget/Concrete.lean) 中的 $n,L$ 是构造索引。三条路线分别适用于阈值

$$
 t_{\rm direct}(n)=\frac{5/32}{(5/2)^n},\qquad
 t_{\rm Cheb}(L)=t_{\rm lag}(L)=2^{-L}.
$$

记 $L_0=\max(L-12,0)$，$\ell(s)$ 为满足 $s\le 2^i$ 的最小非负整数 $i$。设 $b_0=\ell(L_0)$，$b=\ell(L+1)$ 和 $p=\ell(16(4b+18)^2)$。对应的准备成本为

$$
\begin{aligned}
m_{\rm direct}(n)&=2n+6,\\
m_{\rm Cheb}(L)&=L_0+12b_0+\lfloor b_0^2/4\rfloor+22,\\
m_{\rm lag}(L)&=L+4p^2+57p+70.
\end{aligned}
$$

每条路线先达到 $103/108$，然后用 $8k$ 门完成相同的尾段。写
$e_k=(25/54)\,10^{-60^k}$。固定 $M,k$，只保留准备成本加 $8k$ 不超过 $M$ 的索引。三条路线各自剩下有限个阈值。它们的并集非空当且仅当 $M\ge6+8k$，等号时只有 direct 可用。把并集的最小元记为 $a_k$，于是

$$
 \operatorname{Certified}(M,k,\delta)\quad\Longleftrightarrow\quad a_k\le\delta.
$$

原构造在 $a_k$ 处的输出满足 $1-e_k\le\pm p(\pm x)\le1$。将最后读出乘以 $1+e_k/2$，不加乘法门。新误差至多

$$
 \max\!\left\{1-(1+e_k/2)(1-e_k),\ e_k/2\right\}
 =e_k(1+e_k)/2 < e_k.
$$

所以 $E_M(a_k)<e_k$，这一严格不等式消除了“只能在闭包里达到阈值”的困难。由第 3 节，在任一连续半代数满射表示 $q$ 下，某个稳健分量在 $a_k$ 处的误差下确界等于 $E_M(a_k)$。在它与 $e_k$ 之间选取误差界，就有一个实际参数 $x$ 满足

$$
 \exists \varepsilon<e_k,\quad
 \forall\delta,\quad\operatorname{Certified}(M,k,\delta)
 \Longrightarrow\operatorname{Fits}(p_{q(x)},\delta,\varepsilon).
$$

该参数属于一个预先固定的稳健分量，其投影位于原始权重的一个稳定分量。取恒等表示即得原始图的结果。见 [one_branch、raw_one_branch 和 universal_one_branch](Lean/SignCompetition/RouteSelection.lean)。

[three_winners](Lean/SignCompetition/Switching.lean) 核对了三个不同的赢家。对 $\delta=2^{-j}$，任意合格的 dyadic 索引都有 $L\ge j$。两条依赖 $L$ 的成本都单调。任意合格的 direct 索引满足 $4j+6<3\,m_{\rm direct}(n)$，由 $(5/2)^2<2^3$ 与 $5/32>1/8$ 得到。代入 $j=1,512,2^{100}$ 分别得到表中的赢家。`common_witness` 证明了同一稳健程序可覆盖这三个点。

如果用完节省下来的门数，则 $k=\lfloor(M-\operatorname{bestCost}(n,L))/8\rfloor$ 也随输入变化。`indexed_robust` 为每个可用的 $k$ 预先给出一组稳健权重，无需在三个路线标签之间选择。这个 Lean 结论允许不同 $k$ 使用不同分量。[一般预算的经典证明](GENERAL.md#8-applying-the-component-statement-to-the-three-certificates) 进一步给出原始权重中所有 $k$ 可以选择同一个分量的论证。

## 5. 四门的逐点结论

四门低于三条准备公式的最低成本。它适合独立检验一个更强的量词顺序，即先固定分量，再对所有间隙逐点取下确界。

对满次数输出，令 $\lambda=[x^{16}]p$，在坐标 $X=x+[x^{15}]p/(16\lambda)$ 下把输出除以 $\lambda$。由 [Necessary](Lean/SignCompetition/Necessary.lean) 和 [Centered](Lean/SignCompetition/Centered.lean)，高低系数按 [四门推导](FOUR.md) 归一后，关键的四个变量满足

$$
 \alpha=-2st,\quad v=-2eF,\quad w=-2eG,\quad z=\alpha e^2-2FG .
$$

[Seed](Lean/SignCompetition/Seed.lean) 固定 $s=1$、$t=-\alpha/2$，显式回写到四门原图。选定 $\lambda$ 的符号，取 $e>0$ 并要求 $(\alpha\ne0\ \lor\ FG\ne0)$。参数域道路连通。令 $y=e^2$，得到

$$
 \alpha y^2-zy-vw/2=0,\qquad
 \Delta=z^2+2\alpha vw=(\alpha e^2+2FG)^2.
$$

从输出恢复系数、平移和余项的运算在 $\lambda\ne0$ 处连续。每个**可行**满次输出都满足上式对应的判别式非负性和系数重构恒等式，故二者延拓到全可达闭包的满次部分。[Inverse](Lean/SignCompetition/Inverse.lean) 和 [Fold](Lean/SignCompetition/Fold.lean) 在给定解处选择局部正根，包括判别式为零的情形。当 $\alpha=0$ 时使用有理化的根公式。恢复 $e,F,G$ 后回写到原图，得到通过该点的局部提升。

[Lift](Lean/SignCompetition/Lift.lean) 用 P1 的 `subset_stableCore_of_isOpenMap` 和连通分量定理，将这个族放进同一个原始稳定分量。满次数在全部权重中稠密。改变 $e,F,G$ 的共同符号保持输出，闭包又允许趋近 $e=0$。固定 $\lambda$ 的符号就能逼近该符号下的所有满次输出。最后

$$
 p(x)\longmapsto -p(-x)
$$

保持预算，交换十六次系数的符号，对**所有** $\delta$ 同时保持误差。因此对任意给定的参考程序和 $\eta>0$，分量内存在一个程序，将参考程序的整条误差曲线一致逼近到 $\eta$ 以内，见 [Images](Lean/SignCompetition/Images.lean) 和 [Profile](Lean/SignCompetition/Profile.lean)。

最后 [robust_all_gaps](Lean/SignCompetition/Bridge.lean) 用 P1 的 `universal_component_lift_robust` 把稳定分量的闭输出提升到一个稳健分量，再用 P0 的 `component_surj_of_connected_fibers` 证明加入连续、开放、满射且纤维连通的再参数化后，仍有一个稳健分量实现相同的全部逐点下确界。该分量先于间隙选定。没有假定下确界由精确优化器达到。

## 6. 零门的两个量词检验

[Zero](Lean/SignCompetition/Zero.lean) 给出连续的逐点最优权重，对应 $p_\delta(x)=2x/(1+\delta)$，且 $E_0(\delta)=(1-\delta)/(1+\delta)$。如果把截距和斜率都冻结，则

$$
 \min_{a,b}\ \sup_{0<\delta<1}
 \left(\mathcal E_\delta(ax+b)-E_0(\delta)\right)=\frac18.
$$

设额外误差不超过 $B$。利用正负两侧消去截距，在 $\delta=1/3$ 得 $a\ge3/2-3B$，令 $\delta\uparrow1$ 得 $a\le1+B$，所以 $B\ge1/8$。斜率 $9/8$ 和截距零达到此界。这说明固定权重与固定结构的优化问题确实有别。

[Artificial](Lean/SignCompetition/Artificial.lean) 将 P1 的 `deadzoneMap` 作用在斜率坐标，定义

$$
 q(b,t)=\big(b,4/3+\max(t-1,0)+\min(t+1,0)\big).
$$

这是连续、半代数、纤维连通的满射，并且紧集的逆像仍紧。原始权重一个也没有丢失。它在 $|t|\le1$ 的平坦段破坏了局部开放性。原始图只有一个稳健分量，重新表示后恰有两个。下表是两个分量在各自内部重新优化权重时的**误差下确界**。

| 参数区域 | $\delta=1/4$ | $\delta=3/4$ |
|---|---:|---:|
| $t<-1$ | $2/3$ | $1/7$ |
| $t>1$ | $3/5$ | $1/3$ |
| 全模型 | $3/5$ | $1/7$ |

由此得到一个可精确核对的例子。换表示可以制造逐点赢家切换。取两个间隙中较大的误差时，右侧分量已经达到全模型的 $3/5$。这和第 3 节的最坏情形等式相容。由于斜率的平坦段会把开集压到一条直线上，这个满射缺少 P0 表示不变性定理要求的开放性。保留原始权重的恒等表示已经能够消除这次分裂。
