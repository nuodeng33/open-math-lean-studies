# 临界相变的原矩阵极限

[研究原稿](../../CUBIC-TRANSITION.md) 第 1 节，固定版本 `084c682fdabdd61b3dacb44b6bfecb195a22f322`，Git blob `fedcb3991f08f7fc44965fc5d020bd564cb2c026`。各声明前缀为 `StructureCompetition.CubicTransition.`。连接固定高度和临界高度的共同部分见[有限菜单与矩阵值](TRANSITION.zh.md)，连续函数、积分解及显式常数见[积分核对](PROFILES.zh.md)。

## 范围

设 $t≥1$ 为固定实数，维数 $n=d(N)$ 最终为正，$k=k(N)→∞$，$k/n→0$。设 $α$ 为固定实数，$b=n^{-1/t}(1+α/k)$。在 $α<1/t$ 时同时有如下结论。

- 判据 $\int_0^1 G_c(x)^{-1}\,dx=1$ 恰有一个正解 $c$。
- 若实数序列 $a$ 最终满足 $2a^3=b$，则 $a$ 最终为正。对实对称或复 Hermitian 三次映射 $A↦A^3-3a^2 A$，任取最终紧且夹在相应 Schatten 单位球面和闭球之间的测试集，$k^{t+1} W_R^t$ 和 $k^{t+1} W_M^t$ 同时趋于 $c$。
- 对每列最终合法且经同一缩放后误差趋于 $c$ 的非空切分菜单，点数除以 $k$ 趋于一。每个计数除以 $n$ 后的经验分布函数在全实轴上一致收敛到密度 $1/G_c$ 的分布函数，区间外分别取零和一。

对应 [CriticalMatrix](../StructureCompetition/CubicTransition/CriticalMatrix.lean) 的 `critical_matrix_limit`。前提中没有另加局部费用极限、端点正权重或最优分配连续性。$α≥1/t$ 的有限维零误差另由 `critical_zero` 给出，包含等号。

## 有限整数判据如何给出极限

把间隙写成 $x=p/n$、$y=q/n$、$G=k(y-x)$，右侧权重为 $1-y$。取 $U=ku/n$、$V=kv/n$、$s=U+V$。下列编号与原稿各步对应。

|编号|声明|数学内容与直接依赖|
|---|---|---|
|08-TR-8|[CriticalScale](../StructureCompetition/CubicTransition/CriticalScale.lean) 的 `criticalTerm_eq`、`critical_factor`、`critical_pair_bound`、`increment_tendsto`|用 `fixed_signCost` 的缩放把目标 $c=k^{t+1} w^t$ 代回式 (E)。两条切线夹住 $k((1+z/k)^t-1)$，对任意收敛的 $z$ 序列，极限为 $t$ 乘其极限。允许符号改变和零增量。|
|08-TR-9|[CriticalSplit](../StructureCompetition/CubicTransition/CriticalSplit.lean) 的 `critical_spare_split` 和 [CriticalWitness](../StructureCompetition/CubicTransition/CriticalWitness.lean) 的 `critical_eventually_above`、`critical_long_gap_law`|利用式 (4) 的严格次水平和 `critical_weight_slack` 找正长度，保留 $s<G$ 的严格余量。以 $k/n$ 为步长向下取整后，两侧判据仍成立，端点可舍去多余项。$G→∞$ 时取两个趋于一的长度，任意固定正费用最终可行。|
|08-TR-10|[CriticalNecessary](../StructureCompetition/CubicTransition/CriticalNecessary.lean) 的 `critical_one_upper`、`critical_pair_upper` 和 [CriticalUpper](../StructureCompetition/CubicTransition/CriticalUpper.lean) 的 `critical_cost_upper`|由 `critical_weight_lower`、Bernoulli 不等式、`tangent_objective` 和式 (4) 在闭区间上的最大值控制三种实际边，保留两侧长度之和至多等于间隙的约束。|
|08-TR-11|[CriticalLaw](../StructureCompetition/CubicTransition/CriticalLaw.lean) 的 `critical_sequential_law`、`critical_uniform_edge_law`、`critical_edge_assumptions`|在任意有界缩放长度内，沿边任意采样点都有一致费用极限。包含缩放长度趋零和实际重合的墙点。整数网格、短边与长边条件由程序推出。|
|08-TR-12|`critical_edge_spacing`、`critical_matrix_limit`|用 `critical_spacing` 的充分方向和 `transfer_matrices`、`transfer_cuts` 推出式 (3) 及分布，毋须 SPACING 末段的反向断言。|
|08-TR-13|[固定高度的补证](FIXED_UNIFORM.zh.md) 中的 `fixedMinimum_isLeast`、`fixedMinimum_eq_one_iff`、`fixed_uniform_edge_law`|第 2 节任意非负高度的最小值、联合连续性、两端发散和有限边一致极限，端点只按合法角色计费。|

上界有一个直接可检查的有限形式。令 $r=t/(t+1)$，$v=G+|tα|G/k$，把式 (4) 的分子记为 $B(v)$。若 $1+α/k≥0$，任一实际正长边的缩放费用 $C$ 都满足
$$
 C\big(x^r+(1-y)^r\big)^{t+1}≤B(v).
$$
它保留全部可行的正整数见证。即使两权重同时为零，仍不作除法。有界缩放间隙的收敛子列满足 $x,y→x_0$，分母趋于严格正的 $M(x_0)^{t+1}$，且 $v-G→0$，此时才取商。负漂移的受限极值 $s=G$ 未被舍去。

## 08-TR-14　真实分量与重复计数

[ComponentLabels](../StructureCompetition/CubicTransition/ComponentLabels.lean) 的 `component_labels` 从每个尺寸的连续满射表示和 $a>0$ 出发，为每个稳健分量、每个稳定分量各选一个固定标签。它的全部输出都在该标签给出的切分闭像内。标签可以重复，不能随测试目标改变。取恒等表示可直接用在原矩阵上。这里只对实际选中的菜单要求有限，表示的全部分量不必有限。

以 $N$ 为序号，令 $T_N$ 是最终非空、大小至多 $k_N$ 的分量菜单，$U_N$ 为标签去重后的集合。对前述测试集，`Labelled.menu_le` 给出切分菜单误差不超过分量菜单误差。用已证有限最优值从下方夹住，若原分量菜单的缩放误差趋到原问题最优常数，则 $|U_N|/k_N$ 和 $|T_N|/k_N$ 都趋于一。由 [Assignments](../StructureCompetition/CubicTransition/Assignments.lean) 的 `assigned_error`、`assigned_limit`，保留每个标签的重数对极限分布没有影响。两种经验分布函数在全实轴上一致收敛。

- `fixed_component_limit` 使用 $0≤ζ<1$、伸缩系数 $k$ 和积分密度 $H/J$。$ζ=0$ 时结论适用于满足标签条件的族。应用 `component_labels` 到三次矩阵实际分量时仍须 $a>0$。
- `critical_component_limit` 使用 $α<1/t$、伸缩系数 $k^{t+1}$ 和密度 $1/G_c$。正水平存在唯一性见 08-TR-12。

给定的表示若无法达到原映射的最优渐近常数，上述蕴含没有断言它存在满足前提的菜单。

## 复验记录

219 模块的早期批次曾通过编译和公理检查，完整重放遇到内存不足。定位到 `CriticalScale` 与 `CriticalLaw` 中三处网格边的隐式定义相等转换。修订后的 `edge_change` 和 `critical_edge_fixed` 只传递同一网格边的存在证据。两种缩放费用保留各自的定义，原有极限定理的假设与结论不变。

验收使用 `chapter8f-lean.tar`，SHA-256 为 `8dbc05cb1e2a5c4597ee69a50defdfd18efdea00fdb881739a09dfe8a672b88a`。空项目目录构建后逐源检查 239 项，公理清单 1,678 项，全部本地常量 5,082 项。发行版 LeanChecker 的 `replayFromImports` 对 239 项全部成功。仅含标准公理的子集。可用 `--replay-batch 0` 改为逐个调用发行版命令行检查器。

[独立数学复审](TRANSITION_REFEREE.zh.md) 包括早期证明和修订后的两项转换。[固定高度盲审](TRANSITION_FIXED_BLIND.zh.md) 重新验证 137 模块。[临界高度盲审](TRANSITION_CRITICAL_BLIND.zh.md) 和[分量与矩阵补审](MATRIX_FINAL_SUPPLEMENT_BLIND.zh.md) 共用一次独立的 173 模块空目录重建和完整重放。
