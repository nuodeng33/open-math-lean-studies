# 三次逆映射与误差曲线的独立盲审

**结论。** 指定范围的主要数学结果通过。冻结版给出了从矩阵映射、实际连通分量到误差和最优菜单的证明链。端点和单边各自的最大值、显式递增路径、私有点在全部分量中的唯一性，以及有界算子范数测试对任意表示的扩展值最小性，部分只在冻结版中以等价判据或可组合引理出现。我在隔离目录用 Lean 验证了这些推论。原稿的二次方程及代数比较旁论未找到对应的专门声明。下文按冻结版和独立推论分别说明。

## 1. 先读原稿所得的判据

先从 Git 提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 读取 `StructureCompetition/` 下四篇原稿，在读取冻结包前登记范围和量词。`INTRINSIC.md` 和 `STABLE-CORE.md` 用来确定策略、输出闭包、表示和误差的含义。复核对象是 `MATRIX-POLYNOMIAL.md` 的适当性、§1、§4、§5 及 `CUBIC-MENUS.md` §§1–2。未采用其他报告、台账、既有验证结果或作者记录。二分、贪心及其复杂度、Python 实现、论文优先权和矩阵多项式 §§2–3 中单独的计数与次数最优问题不在本次判定范围。

- 取任意 $n\ge1$、$\mathbb K=\mathbb R,\mathbb C$，输入是整个实对称或复 Hermitian 矩阵空间中的矩阵 $A$。实多项式 $p$ 次数为正奇数，按原稿约定把首项系数归一为正。要求 $f(A)=p(A)$ 连续、满射、适当。逐点开集 $O_f$、稳健开集 $R_f$、稳定核 $M$ 相同，当且仅当谱避开严格局部极值且不同谱点有不同像。驻点拐点不切分。按输出谱升序标记输入支，分量恰由各开像区间可选严格递增数列的词给出，闭输出逐坐标落在相应闭像中。
- 每个正整数预算 $j$ 在看见目标前选择非空有限菜单，大小至多 $j$。先对成员取点态最小闭像距离，再对测试集取上确界，最后对菜单取下确界。表示是任意保留输入矩阵的连续半代数满射 $q:Q\to P$，无开映射、适当性或截面前提。两种分量规则的表示最小值均由原模型同时达到。原稿的严格优势以自适应基准零为参照。
- §4 对 $a>0,\ b=2a^3,\ p(x)=x^3-3a^2x$，要求三支闭像为 $(-\infty,b],[-b,b],[-b,\infty)$，全部 $3^n$ 个词可行，极大闭输出恰有 $n+1$ 个。切口 $p_+$ 等价于 $\#\{\lambda>b\}\le p_+$、$\#\{\lambda<-b\}\le n-p_+$。当 $0<b<n^{-1/t}$ 时，单位 Schatten 球面上每个切口有仅含 $\pm n^{-1/t}$ 的私有谱，恰需 $n+1$ 项。$a=0$ 时全空间有唯一连续立方根，一项足够。参数趋于零及有限目标收敛时仍有紧性。
- §5 对所有 $R>0,\ \delta\ge0,\ j\ge1$，测试和距离均取算子范数。记 $\tau$ 为各支闭像两端扩大 $\delta$ 后覆盖 $[-R,R]$ 所需的最小项数。球上的阈值为 $B(n,\tau)=\binom{n+\tau-1}{n}$，即 $W_j\le\delta\iff B\le j$。全空间改用覆盖整条实线的 $\tau$，允许无限误差。球面在 $\tau=1$ 时需一项，在 $\tau\ge2$ 时需 $B-\binom{n+\tau-3}{n}$ 项。三次转折为 $\max(0,R-b)$，等号归一项。临界值只可能是零、测试区间端点与有限支端点的距离、有限支端点正间距的一半。
- 对任意有限非空有序分块，各块有自己的正阶数 $n_i$ 和多项式 $p_i$，误差取算子范数的最大值。逐点开性、分量及闭像按块相乘。球阈值为 $\prod_i B(n_i,\tau_i)$，球面从此积中减去 $\prod_i I(n_i,\tau_i)$，其中 $\tau_i\le2$ 时 $I=0$，否则 $I=\binom{n_i+\tau_i-3}{n_i}$。同一多项式的 $n$ 个标量通道在球上需 $\tau^n$ 项。
- 三次菜单取任意实数 $1\le t<\infty$ 及单位 Schatten 闭球或球面，误差也用该范数。$N=\min(n,\lceil b^{-t}\rceil-1),\ r=n-N$ 时零误差最小项数 $K_0=1+\lfloor N/(r+1)\rfloor=\lfloor(n+1)/(r+1)\rfloor$。严格优势恰当 $2N>n$，包括 $N=0$、$b^{-t}$ 为整数及 $2N=n$ 的边界。
- 对每个非空 $T\subseteq\{0,\ldots,n\}$ 和 $w>0$，令 $F_p(u,w)=(p+u)(b+wu^{-1/t})^t$。存在同一目标使所有选中距离至少为 $w$，当且仅当 $p=\max T$ 或 $n-\min T$ 的某个整数 $1\le u\le n-p$ 给出 $F_p\le1$，或者某相邻切口 $p<q$ 有整数 $u,v\ge1,\ u+v\le q-p$ 且 $F_p(u,w)+F_{n-q}(v,w)\le1$。误差严格超过正容差时成本用严格小于一。还须核对实际矩阵上的最优裁剪、单侧尾和、每端及每边的最大成功值或零、至多 $j$ 个递增节点的最小瓶颈值、至多两个不同非零谱值的最坏目标、正内边双等号和端点单符号。
- $n\ge2,\ b\downarrow0$ 时在有界球上收敛到 $m=n$ 的签名族，逐点距离改变量至多 $n^{1/t}b$，固定菜单和最优误差相应收敛。比较保持切口标签取极限与先令 $a=0$ 重算分量。原文另有 $t=2$ 的二次计算和有理 $t$、代数 $b,w$ 的代数比较说明。

## 2. 冻结包与独立验证

- 文件为 `E:\mf25-lean-backups\cubic2-lean.tar`，大小 2,160,640 字节。Windows 和 WSL 的 SHA-256 相同，为 `5b69600379cccd4d356a57ebe7e60fe4c835263d45cb3e341b71be129db83e5c`。
- 在 WSL Ubuntu 新建空的私有项目目录，取包中 Lean 源和构建配置。唯一复用的项目路径是 `.lake/packages` 指向既有依赖缓存。Lean 4.37.1，提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，`LEAN_NUM_THREADS=2`。Mathlib 检出提交与锁定值 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` 相同。
- 仅执行 `lake build Audit.AxiomsCubic Audit.AxiomsExtensions Audit.AxiomsMatrixPolynomial`，返回成功。对每个输入源码和三份构建配置比对冻结包字节。源码导入闭包、项目新生成的 `.olean` 名单、私有导入环境的项目模块集合三者均为同一组 101 个模块。含三次菜单 31 个、矩阵多项式 34 个、签名模型依赖 20 个、其他通用依赖 13 个和三个审查入口。Lake 显示的 5,939 项任务包含复用依赖及构建步骤。
- 按该闭包逐一执行 `lean --trust=0 -Dpp.unicode.fun=true -DautoImplicit=false -DrelaxedAutoImplicit=false <源文件>`，101/101 成功。逐一以 `leanchecker <完整模块名>` 重放，101/101 调用返回零。不存在的模块名作为负对照返回非零。重放基于导入环境，汇总模块可能覆盖已检查过的子模块。这些结果只支持本次项目闭包的重建和重放。Lean 内核、Mathlib、其他外部依赖未从零重建。
- 三个入口的 `#print axioms` 各有 228、169、52 条，449 个名称互异。`cutCount_pos` 不用公理，其余 448 条均只用 `propext`、`Classical.choice`、`Quot.sound`。
- 另以 `Lean.importModules` 的 `.private` 级别枚举全部本项目模块记录，并由环境常量表反查。2,784 条记录对应 2,781 个不同常量名，重复的是 `IsOpenAtInTarget.eq_1`、`openLocus.eq_1`、`robustLocus.eq_1`。从每个声明的 `ConstantInfo.getUsedConstantsAsSet` 沿依赖边追踪，并把每个可达公理回传至所有引用它的声明。共触及 44,013 个常量，零未解析引用。按不同本地名称计，2,584 个使用三项标准公理，167 个仅用 `propext`，6 个用 `propext` 和 `Quot.sound`，24 个不用公理。与 449 条打印结果逐一相符。未发现 `sorryAx`、额外公理或公理白名单外依赖。

## 3. 冻结版声明与连接性

下列短名称来自 `StructureCompetition`、`StructureCompetition.MatrixPolynomial` 或 `StructureCompetition.CubicMenus`。除阅读定义和定理类型外，我从新建环境的声明类型和证明项提取了本项目依赖，检查下列关键链条是否真的被使用。

### 矩阵模型、严格极值与适当性

**通过。** `HermitianMat` 是自伴矩阵子类型，`matPoly` 是矩阵上的多项式求值。`sortedEig` 逆序索引 Mathlib 的降序特征值，保留重数。`IsOpenAtInTarget` 对闭值域中的每个邻域作测试，`robustLocus` 取内部，`stableCore` 取所有开限制之并。`isLocalExtr_iff_strictTurningPoint` 用非恒定多项式的有限纤维把弱极值等价到穿孔邻域的严格极值。`matPoly_loci_strict` 经 `openLocus_matPoly_eq` 同时用到了排除碰撞、排除局部极值及反向开放性。`glaeserIter_matPoly_eq_stableCore` 对每个正迭代次数成立。

`componentWord_bijective` 用到了 `isPathConnected_wordFiber`，`isFeasibleWord_iff_exists_strictMono` 恢复原稿的严格可行性，`closure_compOutputs_eq_wordBox` 与 `closure_openRange_eq` 给出式 (2)。`continuous_matPoly`、`surjective_matPoly` 和 `isProperMap_matPoly` 覆盖一般多项式。

### 三次族与归一化

**通过。** `cubicPoly_val` 核对了实际矩阵式。`mem_cubic_range`、`cubic_all_words`、`cubic_component_count` 给出三支和值词数。`component_of_cut` 把每个切口实现为实际分量的闭像，`cut_of_component` 对每个原分量指定一个支配它全部目标的切口。`cut_subset_iff`、`cubic_maximal_closed_outputs`、`cubic_maximal_count` 和 `mem_cut_iff` 给出极大族和式 (3)。`private_sphere_cuts` 对每个切口给定所需的对角目标，并显式排除其他极大闭像。`small_height_count` 把结论接到实际 Schatten 球面上。

`cube_continuous_inverse` 经 `cubeHomeomorph` 用到单调时的谱重建与适当性。`cube_one_strategy` 给出单一实际分量的全覆盖。`isProperMap_cubicFamily` 保留参数，`isCompact_cubic_solutions` 和 `cubic_subsequence` 涵盖紧参数集及收敛参数。若任意放开参数再忘掉它，`cubic_unbounded_zero_fiber` 说明即使零目标也会有无界解。

### 算子范数球、球面、全空间与分块

**通过。** `W_le_iff_ball`、`W_le_iff_sphere_of_two_le` 和 `W_le_sphere_of_tau_eq_one` 给出式 (4)、(5) 的两种情形。`sortedEig_mem_enlarge_of_strategyErr_le` 与 `strategyErr_le_of_monotone_enlarge` 分别给出必要的谱约束及按原区间裁剪的充分性。`cubic_operator_thresholds` 和 `cubic_operator_error` 包括 $R\le b$ 和等号。`finiteRangeEndpoints_eq`、`critical_endpoint_formulas`、`critical_block_errors` 与 `critical_global_formula` 把有限临界值接到数值误差。端点判据允许区间刚好相接。

`globalW` 使用扩展非负实数，先选一个菜单再对所有目标取上确界。`globalW_le_iff_all_balls` 的逆向用有限菜单族把所有失败点放入同一个球。`global_native_curves` 经 `globalW_le_iff`、`tauGlobal_eventually_ball` 和 `global_presentation_isLeast` 覆盖整条实线及两种表示最小值。`globalW_eq_top_iff` 还给出无限误差恰当原始 $\tau>1$ 且 $j\le n$。

`pi_openLocus` 对满射因子证明了逐点开性的乘积规则。`blockMap_loci`、`block_component_classification` 证明了原输入空间中分量、实际像及闭像的乘积等价。`block_native_curves` 经 `pi_witness`、`pi_error_le_iff` 和 `interior_word_count` 得到最大度量下的两种阈值。`edgeWord` 在单字母时仍记边界，`blockInteriorCount` 在一、二字母时均为零。`labelled_scalar_channels` 核对了标量特例。各块可变阶、可变多项式，共用同一底域。

### 三次菜单的阈值与最坏目标

**通过。** `schattenEquiv` 和 `norm_schattenEquiv` 把实际输出的范数及测试集一起换到 Schatten 空间。`cubic_menus` 通过双向支配，给出每个正预算的原模型稳健、稳定误差及自适应零误差。`le_outlierCap_iff` 中用严格的 $Nb^t<1$，`realize_cap` 包含零个越界值的情形。`covers_iff_hits`、`cutCount_eq_div`、`cubic_threshold`、`cubic_ball_sphere` 和 `cubic_strict_advantage` 还适用于夹在单位球面和闭球之间的紧测试集。

`clipExcess_sum_le_dist_rpow` 用正负两侧的 Weyl 界和互不重复的残差索引，允许任意非交换近似矩阵。`clipMatrix_minimizes` 与 `strategyErr_normCut_rpow_tails` 给出取到的精确距离和至多一条活跃尾。`flatten_tail` 用 `excessMass_jensen` 与 `prefix_reconstruct` 覆盖了 $t=1$ 及实数 $t>1$。`signCost_of_tail` 带正支撑位置，`two_tails_gapTest` 因此保留了 $u+v\le q-p$。

`MenuTest` 中两个端点及严格相邻条件、反射后的 $n-q$ 和成本弱不等式均与原稿一致。`menuTest_iff_target` 的两个方向用到 `test_necessary`、`flatWitness_matrix`、`normCut_radial_witness`，同一个球面目标对全部选定成员有效。`menuViolation_iff_error` 与 `W_le_iff_noViolation` 用严格成本不等式处理正容差。`worst_flat_spectrum` 含零误差，`active_gap` 经 `gap_balanced` 给出达到全菜单最大误差的正内边双等号。`all_presentations` 的证明实际经过 `menuCosts_least`、`menuValue_isGreatest`、`menuTest_iff_error`、`menuTest_iff_target`，并同时用到了表示下界及原模型双向支配。

### 极限与非交换

**通过。** `hausdorffDist_normCut_ball_le` 针对同一闭球内的截断，`normCut_error_diff` 针对全部目标，`menuErr_normCut_diff` 针对每个固定非空菜单，`W_normCut_diff` 针对最优值，均有原稿的界。`normCut_zero_eq_sigFamily` 是集合等式，`normCut_zero_eq_squareEffective` 连接实际的签名模型稳健分量。`cubic_noncommutation_ball_sphere` 经 `cubic_square_error_bound`、`cubic_zero_output` 和 `squareEffective_sphere_threshold` 得到精确结论。$1\le j\le n$ 时两种三次误差的右极限均严格大于零参数的值，$j>n$ 时均为零。签名模型自身的稳定误差是零，极限所指的是它的稳健误差。

## 4. 声明覆盖的边界

1. 冻结版的 `menuValue` 取整个端点和相邻边判据的成功值上确界，`menuValue_isGreatest` 证明可达。`menuCosts` 枚举有限菜单。未见单独的逐端、逐边最大值及递增路径对象。我在隔离目录用仅保留一个可用端点或一个可用间隙的菜单，验证了各自的最大值、端点单符号、正内边双等号、路径费用集合与 `menuCosts` 的等式，以及对任意连续满射取到的最小值。
2. 冻结版 `private_sphere_cuts` 的显式量词为全部极大闭像。对每一坐标，严格越过 $\pm b$ 迫使分量词取左或右的指定字母，`componentWord_bijective` 再给出唯一分量。独立 Lean 推导确认所有其他分量闭像均排除该点，含非极大闭像。
3. 实值 `W` 的比较引理按规则带上层分量非空前提。`extendedW` 把无可用菜单的情形赋为 $\infty$。对一般单块和分块的紧球与球面，我用 `extendedW_lower`、`extendedW_finite`、`W_M_le_W_R_comp`、`W_M_le_W_M_comp` 及原模型等式独立验证了扩展值的同时最小性和两种计数阈值。上述三组独立推论均用 `--trust=0` 检查，属于审查时的附加证明，不计为冻结包原有声明。
4. 一般半代数空间的 Hardt 平凡化、任意上层表示在指定维数步的稳定化和上层分量像稠密性，未在本次闭包中作无条件半代数形式化。矩阵自身任意正步已稳定。表示比较直接量化拓扑空间上的连续满射，稳定规则取最大开限制，自适应目标值 `W_inf_target` 对满射确为零。若另将任意上层的 `W_inf_R` 或 `W_inf_M` 识别为它，需要相应稠密性。原稿在半代数情形提供了这种背景。以上结果没有推出任意拓扑表示的全部自适应等式。
5. 未找到对固定 $t=2$ 解二次方程、固定有理 $t$ 且 $b,w$ 为代数数时比较可化为实代数比较的专门声明。实数域上的判据与最优化定理已覆盖这些指数，但没有给出这些具体的计算化简。本文的通过结论限定于上述数学内容。
