# 三次逆分支与算子误差的独立数学复核

## 结论与版本

本轮逐文件核读下列 42 个 Lean 模块，对照固定原文重建论证。**指定范围内未发现使主结论失效的数学反例、量词交换或阈值方向错误。** 两个最容易被扩大解读的结论需要保留限定。

- 任意连续满射上的最小值成立，紧集上要用 `extendedR`、`extendedM` 计入没有可用分量的表示。只由满射性得到的是总像自适应误差为零。对分量族非空的表示，按自身分量定义的自适应误差为零当且仅当测试集包含于这些分量输出并的闭包。
- 原文说两种取极限的操作不可交换。在 $n\ge2$ 的单位球和单位球面，误差确实发生跳变的预算是 $1\le j\le n$。$j\ge n+1$ 时两侧都为零。极限对应方阵符号模型的鲁棒分量误差。

研究底本为 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。逐一用 `git show <提交>:StructureCompetition/<文件>` 读取，以下行号含空行。原文 SHA-256 对 Git 原始字节计算。

| 代号 | 文件 | SHA-256 |
|---|---|---|
| MP | `MATRIX-POLYNOMIAL.md` | `6db2be2293902720615329170e797d6b232479e37a3b163ece2f87491732fa16` |
| CM | `CUBIC-MENUS.md` | `ccd98dcf057959ab242d268211014ad74663fbaad63176cb47e987a5d60c0aba` |
| SC | `STABLE-CORE.md` | `5b245921b44641a36413199cb860709a4cd4aef07d255ff4a1f9df4e778806c7` |

形式化基线为 `a260a47bee70d006616d47865d31d9dcbdec037e`。其中 19 个指定文件的工作树 Git blob 与该提交逐一吻合。另有 23 个指定工作树文件，含补核的 `Balanced`、`Worst`、`Presentations`。末尾记录逐文件 SHA-256，便于区分后续改动。本轮为数学与声明语义复核，未运行 Lean 构建或内核重放。仅按接口使用既有拓扑、谱定理、Weyl 不等式、原球与球面计数等依赖。

## 一、表示、数据和误差的量词

**SC 5–55、75–80，MP 18–30、138–142、215–217，CM 3–10。** 对照 `Basic`、`OpenLocus` 和 `StableCore/Glaeser` 的定义，误差是对每个分量的输出取闭包后求距离。非空菜单 $T$ 先固定，再对每个目标选 $p\in T$，最后对菜单优化。策略数是至多 $j$，预算按正整数解释。原矩阵输入可以针对每个目标另选，证明没有给出整个目标空间上的连续单值选取。

1. `GlobalStrict.matPoly_loci_strict`（以下用文件名加声明名定位）把碰撞条件施于不同输入特征值。正次多项式的每个标量纤维有限，去心邻域可排除等值点，所以普通局部极值与严格局部极值相同。重根处若只有水平拐点，不应切断分支。对重复输出块，若输入在该块上不标量，取不交换扰动即可排除附近逆像。反向在各分离谱簇上取同一局部分支，重谱块内极限为标量。`closure_openRange_eq` 与 MP 的闭区间含义一致。
2. `stableCore` 取所有向固定目标相对开映射的限制集之并。原矩阵多项式有 $R=M=O$，`glaeserIter_matPoly_eq_stableCore` 对任意正步数成立，因此在原文的正阶矩阵目标上涵盖维数步。上层任一相对开限制经连续 $q$ 推到 $q(U)$ 仍相对开，连通分量的连续像只落在下层一个稳定分量中。替换每个上层分量时可以固定下层分量，不依赖目标，也不增加菜单大小。
3. `Native.cubic_menus`、`Exact.cubic_presentation_isLeast`、`Optimization.cubic_finite_optimization` 在紧非空测试集上使用实值误差。`admissibleErrors` 按两种策略分别要求上层分量类型非空，避免把空集的实数下确界误认为可实现的零。`Presentations.extendedW` 改取所有非空、至多 $j$ 元菜单的扩展非负实数下确界。空类型对应 $+\infty$，对原模型有限且非空的分量族，`extendedW_finite` 与原实值一致。`extended_cubic_minimality` 对任意宇宙的连续满射成立，`all_presentations` 把同宇宙内两类表示的最小值写为 `IsLeast`，恒等表示同时实现。这里 $a>0$，$1\le t<\infty$，$K$ 紧且非空。写成标量有限优化时另需 $n>0$ 且单位球面 $\subseteq K\subseteq$ 闭单位球。零参数由 `LimitCubic.cubic_zero_errors` 和 `cubic_zero_presentation_isLeast` 单独处理。
4. `GlobalPresentation` 对全空间使用扩展误差，无需上层分量非空或有限。`global_presentation_minimality` 的比较也允许任意宇宙的上层域，`global_presentation_isLeast` 的取值集同样在给定宇宙形成。均未把“所有表示的最小值”等同于“每个表示自己的误差”。

**反向检验。** 取 $n=1$，将输入实线改为离散拓扑后按恒等映到通常实线。上层每个点都是开单点，而输出单点没有内点，任何非空子集上的限制也不可能是开映射。两种分量族都空。再把此离散空间与一个通常拓扑的有界开区间 $V$ 作拓扑直和，自然映到输入实线。选 $V$ 位于三次函数的一个严格单调分支内，且输出落入 $(-1/4,1/4)$。上层鲁棒和稳定分量各只有 $V$ 一个，故在单位球面上均有 $W_1^R=W_\infty^R=W_1^M=W_\infty^M>0$，而 `W_inf_target` 为零。两个例子检验了 `Native.cubic_presentation_minimality` 第 96 行所用的自适应量。它们超出 SC 的半代数范围。对原文的半代数满射，沿用 SC 所用的有限平凡化及稳定化结论，目标中的稠密开片上局部是投影，逆像中的点属于鲁棒开集，故分量输出并稠密。对一般半代数表示的完整平凡化和维数步稳定定理不在本次 Lean 文件中。

## 二、算子范数、临界值与零参数

**MP 205–279。** `GlobalMenu.globalW_le_iff_all_balls` 的逆向是本段关键。如果每个候选菜单都在某点失败，原模型只有有限多个预算内菜单，把这些点装入同一个有限半径球即可导出矛盾。不能仅从每个球存在一个菜单直接交换量词。`GlobalLine.tauGlobal_eventually_ball` 同样先固定 $\delta$，再包住标量分离见证，所需半径可以依赖 $\delta$。套用原球公式得到

$$
W_j^{\rm 全空间}\le\delta
\quad\Longleftrightarrow\quad
\binom{n+\tau_\delta(\mathbb R)-1}{n}\le j.
$$

有限扩张无法把有有限端点的区间变为整条实线。外侧两支经足够大的有限扩张总能覆盖实线。因此 `globalW_eq_top_iff` 的无穷情形恰为 $\tau>1$ 且 $j\le n$。$j\ge n+1$ 已可有限，但不保证为零。`component_distance_attained` 所取最近点在分量的闭输出中，未要求它位于原开分量的实际像内。

**MP 240–244。** `CriticalSets` 只列严格极值点的函数值，先证明这些值与全部有限端点集合相同。任意相同端点的差贡献零，水平拐点无贡献。全线候选为零与正端点差的一半，有界区间再加各端点到 $\pm R$ 的距离。候选允许冗余。

- `CriticalTransfer`、`CriticalCover` 取不超过 $\delta$ 的最大候选 $d$。若 $a+d<x$、$x<c-d$，则 $(c-a)/2>d$，按候选选择必有 $(c-a)/2>\delta$，从而 $a+\delta<c-\delta$。加入 $-R,R$ 的约束同理。有限严格上下界之间可选同一个 $y$，使任何在 $\delta$ 时含 $y$ 的区间，在 $d$ 时都含 $x$。这保留所有子族的覆盖性，包括端点刚接触、空端点集、单边无界等情形。
- `CriticalEndpoint.intervalCover_iff_endpointCover` 要求 $a<b$，适用于 $R>0$ 和全线。第一段要向右越过 $a$，以后每个在 $[a,b)$ 的已选右端点都要有从其左侧或该点出发、向右严格延长的一段。若实点 $x$ 遗漏，在左端点不超过 $x$ 的已选段中取最大右端点，延长条件立即矛盾。比较中允许两段恰好相接。单点测试 $R=0$ 不可直接套用。
- `CriticalErrors.critical_endpoint_formulas` 在球和球面给出最小成功候选。球面在 $\tau=1$ 单列一个字母，$\tau=2$ 时内字母数为零。`critical_block_errors` 采用有限非空、各阶为正的独立块及最大范数，分别计算球计数的乘积和内字母计数的乘积再相减。候选取各块并集，未声称这些候选都会改变最优值。`CriticalGlobal.critical_global_formula` 使用扩展实数的空集下确界处理全线无成功候选。`endpointCoverCount` 是有限约束的数学刻画，不附带可执行排序程序或复杂度证明。
- `Operator.cubic_operator_thresholds` 和 `cubic_operator_error` 在球与球面都得到 $j\le n$ 时误差 $\max(0,R-b)$，$j>n$ 时为零。等号 $\delta=R-b\ge0$ 时已能用一支。$R\le b$ 时非负容差域内一直只需一支。

**MP 199–203。** `CubeProper` 使用 $|x|\le\max(2|a|+1,|x^3-3a^2x|)$ 控制输入谱，保留参数的映射 $(a,A)\mapsto(a,p_a(A))$ 为真映射。若忘掉无界参数，$A=\sqrt3\,aI$ 的输出恒为零，不能推出一致紧性。`CubeHomeomorph` 由标量严格递增及谱重构得到立方的全局单射，再用满射和闭映射得连续逆。`cubic_tendsto_cubeRoot` 只要求参数趋零、输出收敛，原像的选取没有连续性前提。`cube_one_strategy` 此时覆盖的是实际像。

## 三、从三次分支到真实的 Schatten 距离

**MP 183–197，CM 3–35。** `Folds` 得到极值点 $-a,a$ 的值 $b,-b$，其中 $a>0$、$b=2a^3$。三个开像都含 $(-b,b)$，故任意字都能取严格递增谱，分量数为 $3^n$。`Cuts` 令 $p$ 为右字母个数。按目标特征值升序，前 $n-p$ 位上限为 $b$，其余位下限为 $-b$。任意字中严格大于 $b$ 的位置只能来自右字母，严格小于 $-b$ 的位置都在其补集中。于是整个闭输出由同一 $B_p$ 支配。每一切点又确实对应一个分量闭输出，幅值大于 $b$ 且符号数固定的平谱分离各切点。因此极大闭输出恰有 $n+1$ 个。

- `Mass.le_outlierCap_iff` 将 $N$ 的上界化为 $N\le n$ 且 $Nb^t<1$。$\pm b$ 本身不算越界。`Flat.realize_cap` 对正上界用 $N$ 个幅值 $N^{-1/t}$ 的非零项，$N=0$ 时单独取球面点。`Cover.covers_iff_hits` 对任何夹在球面和闭球之间的测试集成立。
- `Threshold` 对每个拆分 $i+(N-i)$ 要求菜单击中闭整数区间 $[i,i+n-N]$。较小总数只会放宽条件。间距 $n-N+1$ 的起点产生不交区间，取这些区间的右端点又击中全部区间，故 $K_0=\lfloor(n+1)/(n-N+1)\rfloor$。`Exact.cubic_strict_advantage` 的严格条件为 $2N>n$。$2N=n$ 只需一项。若 $b=n^{-1/t}$ 则 $N=n-1$，不能沿用严格小带宽时的 $n+1$ 结论。
- `Metric.schattenEquiv` 是将目标搬到指定范数空间的同胚。`norm_schattenEquiv`、`ClipBounds.dist_schattenEquiv_rpow_desc` 分别核对范数和差矩阵的距离幂。原升序谱与符号模型的降序谱相反，通过反序置换保留重数。仅计数所用 $t>0$ 可以弱于范数定义所需的 $1\le t<\infty$。

**CM 63–76。** 令 $m=n-p$，目标升序谱用零起始指标 $y_i$，任意 $Z\in B_p$ 的残差 $Y-Z$ 以降序记为 $\mu_i$。复核 `ClipBounds` 的两个 Weyl 估计得到

$$
i<m:\quad (y_i-b)_+\le|\mu_{m-1-i}|,\qquad
i\ge m:\quad(-y_i-b)_+\le|\mu_{n-1-(i-m)}|.
$$

前式利用 $Z$ 的降序第 $p$ 项至多为 $b$，后式对 $-Y,-Z$ 应用同一估计。两个索引分别反转 $[0,m)$、$[m,n)$，没有残差被重复计费。$p=0,n$ 时相应一侧为空。此下界覆盖不与目标交换的近似矩阵。`ClipMatrix` 对前段取 $\min(y_i,b)$，后段取 $\max(y_i,-b)$，跨段也保持升序。同一特征基下的残差对角元未必有序，借特征多项式和置换求和仍达到下界。`ClipDistance.strategyErr_normCut_rpow_tails` 给出实际最小距离的 $t$ 次幂。$b\ge0$ 时若前段有正超额，后段必已满足下界，反向同理。重谱时最优矩阵可以不唯一。

## 四、固定菜单的误差、严格判据和最坏目标

**CM 39–106、138–141。** 以下 $n>0$、$1\le t<\infty$、$b\ge0$，$T\subseteq\{0,\dots,n\}$ 非空，$w>0$。允许 $b=0$ 的是带标签的切点问题。

1. `Excess.excessMass_jensen` 以加权向量的 Minkowski 不等式证明 $\phi(s)=(s^{1/t}-b)_+^t$ 在非负轴的凸性。把 $s_i^{1/t}$ 上界为 $b+(s_i^{1/t}-b)_+$，各分量乘权重的 $1/t$ 次幂即可，包含 $t=1$ 和折点。
2. `Prefixes`、`Flatten` 对递减非负质量列 $x_1,\ldots,x_n$ 设 $x_{n+1}=0$、$s=\sum x_i>0$，以 $k(x_k-x_{k+1})/s$ 为权重恢复各长度为 $k$ 的平前缀凸组合。尾和是凸函数，故有正权重前缀至少达到原尾和。正权重保证 $x_k>0$，不会额外占用另一符号的槽位。`Cost.signCost_of_tail` 先由 $w>0$ 保证该符号的总质量非零，再得 $k=p+u$ 且 $u\ge1$。最小所需质量恰为 $F_p(u,w)=(p+u)(b+w u^{-1/t})^t$。
3. `Signs` 与 `Necessity.two_tails_gapTest` 分别按正谱反序、负谱正序收集质量。若一侧在 $p$、另一侧在 $q$ 达到 $w$，两支正权重的末位在原谱中符号相反而严格分离，故 $(p+u)+(n-q+v)\le n$。这正给出 $u+v\le q-p$，包括两块刚好占满的情形。`extreme_or_adjacent` 在同一目标上按超额的符号划分整个有限菜单，两类皆有时取前一类最大项和后一类最小项，必为相邻切点。只有一类时取 $\max T$ 或反射容量 $n-\min T$。间距一的边不允许两个正整数尾长。
4. `Sufficiency` 反向构造 $p+u$ 个正平台和 $n-q+v$ 个负平台，分别使用 $b+w u^{-1/t}$、$b+w v^{-1/t}$，其余取零。端点仅需一个平台。`LimitRadial` 用每个切点对 $[0,1]$ 内非负缩放封闭，得到球内同一个目标的球面延拓同时支配所有切点。于是 `Optimization.menuTest_iff_target` 给出 $\exists x\in K,\ \forall p\in T,\ d(x,B_p)\ge w$，未把目标放入对 $p$ 的全称量词内。对紧 $K$，连续的菜单点误差达到最大值，`menuValue_isGreatest` 包含零误差情形。`menuCosts_least` 对有限多个至多 $j$ 元菜单取最小，原文所说的瓶颈值由此确定。`successfulErrors` 自身是实数集，不能据此声称已给出有限精度求根算法。
5. `Strict` 用固定整数长度下成本在 $w>0$ 的严格递增和连续性证明严格违反等价于同一长度能通过某个更大误差。即 $\text{成本}\le1$ 对应可以达到 $w$，$\text{成本}<1$ 对应可以严格超过 $w$。判定预算内最小误差 $\le w$ 要找**一个**没有严格违反的菜单。某一对长度恰好等于一，仍需排除其他长度和其他边的严格违反。$w=0$ 要走零误差覆盖判据。例如全菜单没有任何正长度测试，却必有目标使各距离均不小于零。
6. `Balanced.menuValue_tight` 在正的菜单最坏值排除了每一种严格违反，故此值上任何成功测试都恰耗尽单位质量。`gap_balanced` 在质量等号时直接给出球面点以及两个相邻切点的相等误差，`Worst.active_gap` 将其用于达到整个菜单值的边。`worst_flat_spectrum` 还包含单符号端点和零误差的秩一球面点。结论是存在至多两个不同非零标量值的最坏谱，重数不限，不声称所有最坏谱都如此。

## 五、保留切点标签的极限

**CM 146–151。** `LimitBound` 给出 $B_p(0)\subseteq B_p(b)$。对 $B_p(b)$ 内矩阵沿同一特征基在零处剪裁，每个改动不超过 $b$，范数不增。因此任一以零为心的闭球截面之间的 Hausdorff 距离不超过 $n^{1/t}b$。全空间各点的距离函数之差、每个固定菜单以及每个正预算的最优值之差也都在 $[0,n^{1/t}b]$ 内，方向为零带宽值减正带宽值。

`LimitSignature` 在同一目标度量里识别 $B_p(0)$ 与正负惯性指数分别不超过 $p,n-p$ 的签名集。$n\ge2$ 时 `LimitCubic.cubic_uniform_limit` 对所有非空紧 $K$ 及所有正预算统一成立，极限是 $W_j^R(\text{squareEffective})$。该方阵模型的 $W_j^M$ 恒为零。`LimitTransition.cubic_noncommutation` 对夹在单位球面和闭球之间的紧测试集给出准确跳变范围。单策略时极限的 $t$ 次幂为 $1-\lfloor n/2\rfloor/n$。例如 $n=3,t=2$ 时为 $2/3$，而直接令 $a=0$ 后实际立方的误差为零。

## 六、独立精确复算

复算使用 Python 3.12.14 标准库，以 `-B` 运行内存脚本。未导入原文程序或其他审计代码。下列有限检查用于寻找错位、边界、反射端点和严格号错误，不能代替一般性证明。

### 1. 五次多项式的全线与球

取 $p(x)=3x^5-25x^3+60x$，导数为 $15(x^2-1)(x^2-4)$，极值按输入顺序为 $-16,-38,38,16$。删去被包含的两个区间后只剩 $(-\infty,-16]$、$[-38,38]$、$[16,\infty)$。复算保留原五段，枚举全部 32 个子族。每个容差下直接检查所有有限分割点、各相邻点的中点和必要的无界尾段，对照端点延长判据。容差取每个候选、相邻候选的中点及最大候选加一，额外比较向下取候选前后的完整覆盖子族集合。共 1,856 项，零差异。

| 测试域 | 实测 $\tau_\delta$ 变化，每档含左端 |
|---|---|
| 全线 | $[0,16)$ 为 3，$[16,\infty)$ 为 2 |
| $R=60$ | $[0,16)$ 为 3，$[16,22)$ 为 2，$[22,\infty)$ 为 1 |
| $R=54$ | $[0,16)$ 为 3，$[16,\infty)$ 为 1 |
| $R=38$ | 恒为 1 |

全线候选为 $0,11,16,27,38$，其中 11 不是计数跳点。$R=54$ 时两类临界事件同在 16，跳过了 2 这一档。取 $n=2$，全线 $j=1,2$ 时应为无穷，$j=3,4,5$ 时为 16，$j\ge6$ 时为零。$R=60$、$j=5$ 时球误差为 16，球面误差已为零，因为 $\tau=3$ 时球面只需 $6-1=5$ 个词。

### 2. $t=1$ 的独立线性规划

固定正、负越界槽数 $i,l$，将带内项设为零，不改变任何切点误差。两列按幅值递减的越界量写为 $z^+,z^-$，可用质量为 $H=1-(i+l)b$。在 $H>0$ 时用齐次性把两列之和归一为 1，再将答案乘回 $H$。允许末项超额为零只会落到实际可行边界。对每个菜单直接求下列线性规划的顶点，未先假定平谱、最坏点在某个间隙或只需两个切点。

$$
\max h,\qquad
h\le \sum_{r>p}z_r^+ + \sum_{r>n-p}z_r^-\quad(p\in T).
$$

两列递减且非负。若 $k=i+l>0$，除总和等式外，有 $k$ 个相邻差或末项非负约束，所有切点合并有 $k$ 个非零尾和约束。正最优顶点必在其中 $k$ 个独立等式上。枚举全部这些等式的组合，仅保留有序非负解，再在原始目标上逐菜单取最小距离并最大化。加入其他菜单产生的可行谱不会超过真实最优值。零最优值单列。

- $n=1,\ldots,6$，$b\in\{0,1/11,1/6,1/4,1/3,1/2,1,5/4\}$，枚举所有非空切点子集。这里 $b=0$ 只检验标签极限。
- 共枚举 8,432 个等式组合，核对 1,968 组菜单最坏值、48 组最小零误差预算。对正阈值同时比较弱、严格测试 5,547 次，其中 813 次刚好达到正最坏值。所有断言通过。
- $n=6,b=1/6$ 时 $N=5$，按 $j=1,\dots,7$ 得 $1/12,1/30,0,0,0,0,0$。若把严格越界改成 $N=\lfloor b^{-1}\rfloor$，会错误要求七项。$n=6,b=1/4$ 时 $N=3$，一项已经足够。
- 非整数指数的单独代数校验取 $a=1/2$、$b=1/4$、$t=3/2$。$b^{-t}=8$，所以 $n=13,14$ 都有 $N=7$，前者需两项，后者在等号边界只需一项。

### 3. $t=2$ 的非对称双侧等号

取 $n=9$、$b=3/33$、$T=\{0,5,6,7,8,9\}$。谱为八个 $-10/33$ 和一个 $17/33$，平方质量 $(800+289)/33^2=1$。按菜单顺序，实际距离平方乘 $33^2$ 得

$$
196,\ 196,\ 245,\ 294,\ 343,\ 392.
$$

故相邻的 0、5 两项均达到 $w=14/33$，对应 $(u,v)=(1,4)$，间隙全部用满，质量恰为一。再给出不依赖平前缀优化的上界。

若所有菜单项距离都严格超过 $w$，恰覆盖区间必落在 $\{1,2,3,4\}$，于是至少一个正越界、至少五个负越界。切点 0 的正超额向量二范数大于 $w$，故正侧质量严格大于 $(b+w)^2=289/33^2$。切点 5 保留四个最大负幅值，余下负超额至多四项，记其二范数为 $S>w$、最大值为 $M$，则 $z=M/S\ge1/2$。四个保留项每项幅值至少 $b+M$，尾部每个正超额 $e\le M$ 满足 $b+e\ge e(b+M)/M$。负侧质量因此至少为

$$
(4+S^2/M^2)(b+M)^2 \ \ge\ (4+z^{-2})(b+zw)^2\ \ge\ 800/33^2 .
$$

最后一步令 $h=2z-1\ge0$，清分母后差为
$(h^2+2h+2)(10+7h)^2-200(1+h)^2=49h^4+238h^3+278h^2+80h\ge0$。总质量将超过一，矛盾。故菜单值恰为 $14/33$，弱测试成功，严格违反失败。

另对不交换近似作核验。取 $Y=\operatorname{diag}(2,5)$、$b=1,p=1$。同基剪裁 $\operatorname{diag}(1,5)$ 的平方误差为 1，用余弦 $3/5$、正弦 $4/5$ 的实旋转共轭该近似矩阵，仍属同一切点，平方误差变为 $409/25$。这项检查只用于核对指标和范数，非交换情形的一般下界来自上文两个 Weyl 估计。

## 七、范围与复现

本轮未审后续求解器、最短菜单贪心与二分算法、CM 108–144 的算法复杂度或 CM 第 3 节的根式比较实现，亦未重新审查 MP 的一般次数尖锐性与系数扰动证明、SC 的普遍稳定化与最后一步尖锐性构造。对这些内容不作形式化完成或程序正确性结论。没有从有限例子推断全体实指数的算法复杂度。

<details>
<summary>复算脚本 A，独立线性规划与严格判据</summary>

```python
from fractions import Fraction as F
from itertools import combinations, chain
from functools import lru_cache
from math import ceil
def solve(rows,k):
    M=[list(map(F,[1]*k+[0,1]))]+[list(map(F,r+[0])) for r in rows]
    for j in range(k+1):
        s=next((r for r in range(j,k+1) if M[r][j]),None)
        if s is None: return
        M[j],M[s]=M[s],M[j]
        q=M[j][j]
        M[j]=[x/q for x in M[j]]
        for r in range(k+1):
            q=M[r][j]
            if r!=j and q: M[r]=[x-q*y for x,y in zip(M[r],M[j])]
    return [r[-1] for r in M]
@lru_cache(None)
def vertices(i,j):
    global bases
    k=i+j
    rows=[]
    for a,b in ((0,i),(i,k)):
        for r in range(a,b):
            rows.append([int(s==r)-int(s==r+1 and s<b) for s in range(k)]+[0])
            rows.append([int(r<=s<b) for s in range(k)]+[-1])
    ret=set()
    for eq in combinations(rows,k):
        bases+=1
        v=solve(eq,k)
        if not v or v[-1]<=0: continue
        if any(sum(x*y for x,y in zip(row,v))<0 for row in rows[::2]): continue
        ret.add(tuple(v[:-1]))
    return sorted(ret)
def Ts(n):
    return chain.from_iterable(combinations(range(n+1),m) for m in range(1,n+2))
def direct(n):
    for k in range(1,n+1):
        D=set()
        for i in range(k+1):
            j=k-i
            for x in vertices(i,j):
                D.add(tuple(sum(x[p:i])+sum(x[i+n-p:]) for p in range(n+1)))
        yield k,D
def candidates(n,T,b):
    for p in (max(T),n-min(T)):
        for u in range(1,n-p+1):
            yield (p+u)*b,F(p+u,u)
    for p,q in zip(T,T[1:]):
        for u in range(1,q-p):
            for v in range(1,q-p-u+1):
                yield (p+u+n-q+v)*b,F(p+u,u)+F(n-q+v,v)
B=list(map(F,['0','1/11','1/6','1/4','1/3','1/2','1','5/4']))
bases=menus=probes=counts=ties=0
for n in range(1,7):
    D=dict(direct(n))
    Z={T:{k:max(min(d[p] for p in T) for d in D[k]) for k in D} for T in Ts(n)}
    for b in B:
        W={}
        for T,g in Z.items():
            E=max([F(0)]+[(1-k*b)*f for k,f in g.items() if k*b<1])
            C=list(candidates(n,T,b))
            assert E==max([F(0)]+[(1-A)/L for A,L in C]),(n,b,T,E)
            menus+=1
            for w in {E/2,E,E+F(1,61),F(1,7)}:
                if w<=0: continue
                assert (E>=w)==any(A+L*w<=1 for A,L in C)
                assert (E>w)==any(A+L*w<1 for A,L in C)
                probes+=1
                ties+=E==w
            W[T]=E
        N=min(n,ceil(1/b)-1) if b else n
        assert min(len(T) for T in W if W[T]==0)==(n+1)//(n-N+1)
        counts+=1
        if (n,b) in [(6,F('1/6')),(6,F('1/4')),(6,F('1/11')),(5,F('1/6'))]:
            print(n,str(b), "N", N, "values", [str(min(W[T] for T in W if len(T)<=m)) for m in range(1,n+2)])
print("bases",bases,"menus",menus,"tests",probes,"equalities",ties,"zero counts",counts)
```

</details>

<details>
<summary>复算脚本 B，端点覆盖与临界候选</summary>

```python
from itertools import combinations,chain
from fractions import Fraction as F
from math import inf
def p(x): return 3*x**5-25*x**3+60*x
e=[p(x) for x in (-2,-1,1,2)]
ranges=[(-inf,e[0])]+[tuple(sorted((x,y))) for x,y in zip(e,e[1:])]+[(e[-1],inf)]
print(e,ranges)
c0={F(abs(x-y),2) for x in e for y in e}|{F(0)}
queries=0
for R in (inf,60,54,38):
    a,b=-R,R
    c=sorted(c0|({F(abs(x-y)) for x in e for y in (a,b)} if R<inf else set()))
    result=[]
    for d in sorted(set(c)|{(x+y)/2 for x,y in zip(c,c[1:])}|{max(c)+1}):
        G=[(x-d,y+d) for x,y in ranges]
        X=sorted({F(x) for x in [a,b,*chain(*G)] if -inf<x<inf and a<=x<=b})
        tests=X+[(x+y)/2 for x,y in zip(X,X[1:])]
        if R==inf: tests+=[X[0]-1,X[-1]+1]
        Y=set()
        for k in range(6):
            for T in combinations(G,k):
                queries+=1
                covered=all(any(x<=s<=y for x,y in T) for s in tests)
                endpoint=any(x<=a<y for x,y in T) and all(any(z<=y<w for z,w in T) for x,y in T if a<=y<b)
                assert covered==endpoint
                if covered: Y.add(tuple(G.index(t) for t in T))
        if d in c: last=Y
        assert last==Y
        count=min(map(len,Y))
        if not result or result[-1][1]!=count: result.append((str(d),count))
    print(R,'candidates',list(map(str,c)), 'transitions',result)
print('queries',queries)
```

</details>

<details>
<summary>42 个被核读文件的工作树 SHA-256</summary>

目录相对 `StructureCompetition/Lean/StructureCompetition/`。用 `Get-FileHash -Algorithm SHA256` 对工作树实际字节计算。基线文件另用 `git hash-object` 与固定提交的 blob 比较。换行规范化可能改变工作树 SHA-256。

| 版本 | 模块 | SHA-256 |
|---|---|---|
| 基线 | `CubicMenus/ClipBounds.lean` | `47df502ca51fbfc34283e3474e87c0f996362dea905917e51da72c78befa22dc` |
| 基线 | `CubicMenus/ClipDistance.lean` | `95badb26b2c57e12790d26574af8ed8080717464bfbdd70370f31ec35dbc2535` |
| 基线 | `CubicMenus/ClipMatrix.lean` | `3298d319243108d31f240ba5f8795b99ba87be8241714a1b576117257ec40e3e` |
| 基线 | `CubicMenus/Cover.lean` | `56ed0ca4468da618fb3b8f4325ae8a4e36f5af6bdf177946de5ef76e4d528d53` |
| 基线 | `CubicMenus/Cuts.lean` | `a440954131048dd4e0b5e6327197b83cfbce961033f469ae0ddf47b0b74fd59c` |
| 基线 | `CubicMenus/Exact.lean` | `b50193498313146bc672fa9b40f896ab05bb39dd4fc5c2b8e37db8053b9988a4` |
| 基线 | `CubicMenus/Flat.lean` | `bb1c113213e5fb5545ef37c6e4e846623876ba84cadca42516d3ec53107eed9c` |
| 基线 | `CubicMenus/Folds.lean` | `a156ff43ea5f3857888ecc1873f573d9957184f230a95ff595ad5569f4dca2f5` |
| 基线 | `CubicMenus/Mass.lean` | `95ac5c33ec7aa7a81ed7fef6a263c8a6115846ee288b87732ea554c4b78ff8ef` |
| 基线 | `CubicMenus/Metric.lean` | `b6bbbe5773f5ad3a18ae750466c882b7d032f2014fe28c4415158d42b182d0d6` |
| 基线 | `CubicMenus/Native.lean` | `0f0ba3388110109ccfebc57f0500625b6fa7af9aaaa98ba8992710c649ae67a5` |
| 基线 | `CubicMenus/Operator.lean` | `419b6ac30ecc5340a0358af01d739dfdc1b5657939714d7dbee4572eb35004b9` |
| 基线 | `CubicMenus/Threshold.lean` | `e895322f71ea8f5da43e73a9d1209dd6dac75694137cb17bac1a9bc969f87edf` |
| 基线 | `MatrixPolynomial/CubeHomeomorph.lean` | `341e9269a433892c32597b57cd2e03830ffd68906ccc260208fbc17fde5aacbd` |
| 基线 | `MatrixPolynomial/CubeProper.lean` | `78145887bd40d7807b74b96d1dd9a9b9d3eb7d2f0ef8fd359a14c4467357dc1f` |
| 基线 | `MatrixPolynomial/GlobalLine.lean` | `433109d4a19e068234a4800e1b865b0c6e6f9f82f071210b6dd8ffa95b3dc90a` |
| 基线 | `MatrixPolynomial/GlobalMenu.lean` | `b2e495c99462c99f29599d2702ace4c3069ea5b6814e98bfcc736eb8266d4d22` |
| 基线 | `MatrixPolynomial/GlobalPresentation.lean` | `8e7ef5f43da702061c0d6ed1e4146dab931209a135c2e960ca2c421d7b3b83ce` |
| 基线 | `MatrixPolynomial/GlobalStrict.lean` | `3f6de597437a86818bf9aef23af53545489dfa099f60a77bf1812fcc54e04b72` |
| 增补 | `CubicMenus/Balanced.lean` | `c6a2bc2c8e89b7cfd82770de15a489e5554925b77697abace2e3a05035e65f9c` |
| 增补 | `CubicMenus/Cost.lean` | `b7e8f3d77e68e5d161401ae901e947d51ccc3844c30f4f92819f57f1ff164b61` |
| 增补 | `CubicMenus/Excess.lean` | `4f87eceaaa5965e3fa86161bd1e3d432abd2b5a03c84b8d83cffa11d168f5369` |
| 增补 | `CubicMenus/Flatten.lean` | `c91ae7a8873642c17ea8290d46602feb74caffaba2494048e66a1f21b16828bd` |
| 增补 | `CubicMenus/LimitBound.lean` | `52d9fd1f8435d7a5980309beb5fdaac181e8dd07e0b712e1c2001a8183a09694` |
| 增补 | `CubicMenus/LimitCubic.lean` | `b597bd2d79c980cc0288d106d32918056b1cf23ec05a75c1ffc6e22a950fe47f` |
| 增补 | `CubicMenus/LimitRadial.lean` | `dc42512e97e9566c3c5f3dcf1c39ad4b6d1661bc5460240594d84738635d3a57` |
| 增补 | `CubicMenus/LimitSignature.lean` | `6d0b7b3d763da14e0e97ebe8cd936474a7e916f3bfa0cd6cc24838e367f0b58f` |
| 增补 | `CubicMenus/LimitTransition.lean` | `6c97905cd019f1e1d935cd719ceb7de0bb41afa2fc62ade0e49e05b1e0c3db48` |
| 增补 | `CubicMenus/Necessity.lean` | `cda1c726a1b45f365019ccc0f3165349218db126f014e50ac66f36c77d225516` |
| 增补 | `CubicMenus/Optimization.lean` | `ed7d02e58824872632cf8f71438c4a0616e0cfd8c6b12cc1aafe72ccb27e8dd1` |
| 增补 | `CubicMenus/Prefixes.lean` | `cd90b0a477535f2d8a0307a5706c17957941f7c5b948699722361bc14aafef16` |
| 增补 | `CubicMenus/Presentations.lean` | `a62dfd1b3d5ad72613084e29f61805a9015283f69c3975f1099039db53cef4d2` |
| 增补 | `CubicMenus/Signs.lean` | `752f3107dccb98b7409ae39774c6c60e9a80c69e0f319ba780231079e8bf578a` |
| 增补 | `CubicMenus/Strict.lean` | `0b77aa0064ddfce101b9c1da0ae55a439d1acdcd4b89e21e6fcb0f5adc6b2547` |
| 增补 | `CubicMenus/Sufficiency.lean` | `56908c4eb3efdadf5d8dcd282efb0ed6d1cac508b661223e8759afa17ec79747` |
| 增补 | `CubicMenus/Worst.lean` | `e796ca68ebc7627f9386c87625c869317c6e21f36300f0ee26ddca5e621f5a4d` |
| 增补 | `MatrixPolynomial/CriticalCover.lean` | `01ddef96cf0936145e858557f952bbe41d9206df5e5ad2bfa72e1c829bcbce9f` |
| 增补 | `MatrixPolynomial/CriticalEndpoint.lean` | `b22a0d3df8a06f529514b6de095093b1a174102d9b2be9a220ba053ed6530447` |
| 增补 | `MatrixPolynomial/CriticalErrors.lean` | `a88a43c59a99b7943bd4b72c5ea146cfa99b7a588a1266ba3db6bc72c0f9f94a` |
| 增补 | `MatrixPolynomial/CriticalGlobal.lean` | `74389114d8ab30aa98da04ba49a0979003d093fd3f193c6b8d604690764cd77d` |
| 增补 | `MatrixPolynomial/CriticalSets.lean` | `56f62d9e7727395f6d8bf83e37e66b68c9ec21d17ef45d0d02494584617cf430` |
| 增补 | `MatrixPolynomial/CriticalTransfer.lean` | `81979016c9ebfc34932ae6ca08132bb12ca26923614af36646325982e3c7c7be` |

</details>
