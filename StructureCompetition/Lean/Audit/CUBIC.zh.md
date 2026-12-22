# 三次族、切分与零误差阈值

研究来源为固定提交 084c682fdabdd61b3dacb44b6bfecb195a22f322 的 [MATRIX-POLYNOMIAL §§4–5](../../MATRIX-POLYNOMIAL.md#4-from-the-scalar-folds-to-a-normalized-test) 与 [CUBIC-MENUS §§1–2](../../CUBIC-MENUS.md#1-an-integer-threshold-for-full-coverage)。除全局误差专题外，本页声明名统一以 `StructureCompetition.CubicMenus.` 开头，入口为 [CubicMenus.lean](../StructureCompetition/CubicMenus.lean)。计数总按闭输出，含重数的矩阵谱按升序排列。允许实对称和复 Hermitian 两个域。

## 原模型与度量

取阶数 n≥1，映射 X↦X³−3a²X，a>0，b=2a³。切分位置 p 是右支的个数。目标采用 Schatten t 范数，实数 t≥1。N=min(n,⌈b^(−t)⌉−1)，r=n−N，k=1+⌊N/(r+1)⌋。算子范数的半径 R 另取任意正数。

|编号与出处|原文量词、结论与声明|依赖与边界|
|---|---|---|
|08-CU-01 · 矩阵 §4|三支闭值域为 (−∞,b]、[−b,b]、[−b,∞)，所有 3ⁿ 个词都可行，鲁棒分量正好 3ⁿ 个。见 `cubic_extrema`、`cubic_critical_values`、`mem_cubic_range`、`cubic_all_words`、`cubic_component_count`。|[Folds](../StructureCompetition/CubicMenus/Folds.lean)，显式取公共开值域中的严格递增谱，再接分量双射。|
|08-CU-02 · 矩阵式 (3)|切分 p 的闭像恰为严格高于 b 的计数≤p 且严格低于 −b 的计数≤n−p。每个分量闭像受同一切分支配，n+1 个切分恰为全部互异极大闭像。见 `mem_cut_iff`、`cutWord_box`、`component_of_cut`、`cut_of_component`、`cubic_maximal_closed_outputs`、`cubic_maximal_count`。|[Cuts](../StructureCompetition/CubicMenus/Cuts.lean)，必要性用有序谱的前后段计数，极大性用 `flat_private`。|
|08-CU-03 · 矩阵 §4|b<n^(−1/t) 时，每个切分 p 有全幅平坦单位球面目标，在所有极大闭像中只属于 p。球面精确需要 n+1 个成员。见 `private_sphere_cuts`、`small_height_count`。|[Cover](../StructureCompetition/CubicMenus/Cover.lean) 和 [Exact](../StructureCompetition/CubicMenus/Exact.lean)，不将两个不同目标不能共用一个成员混同于指定切分的独占性。|
|08-CU-04 · 矩阵 §5|对任意 δ≥0，球与球面的策略阈值在 δ<max(0,R−b) 时为 n+1，其余为 1。预算 j=1,…,n 的误差均为 max(0,R−b)，更大时为零。见 `cubic_tauBall`、`cubic_operator_thresholds`、`cubic_operator_error`。|[Operator](../StructureCompetition/CubicMenus/Operator.lean)，两个端点在无法单支覆盖时给出分离见证。仅本行采用算子范数。|
|08-CU-05 · 菜单 §1|单位球严格带外特征值数≤N，所有 N 的正负分配都由球面达到。见 `le_outlierCap_iff`、`outliers_on_ball`、`cap_eq_order_iff`、`realize_split`、`realize_cap`。|[Mass](../StructureCompetition/CubicMenus/Mass.lean) 与 [Flat](../StructureCompetition/CubicMenus/Flat.lean)，包括 b^(−t) 为整数、N=0。|
|08-CU-06 · 菜单式 (1)|覆盖等价于击中 [i,i+r] 的每个整数区间，0≤i≤N。最小数为 k=⌊(n+1)/(r+1)⌋。存在显式最优菜单。见 `lower_bound`、`endpointCuts_hits`、`endpointCuts_card`、`cutCount_eq_div`、`covers_iff_hits`、`cut_cover_threshold`。|[Threshold](../StructureCompetition/CubicMenus/Threshold.lean) 取互不相交的区间并选各自右端点。覆盖判据适用任意夹在单位球面和闭球之间的测试集。|
|08-CU-07 · 菜单 §1|先改变输出度量，再形成映射及分量。任意非空紧集、任意 j≥1，原鲁棒和稳定误差都等于切分菜单值，自适应误差为零。两种表示最小化由恒等表示同时达到。见 `norm_schattenEquiv`、`cubic_menus`、`cubic_presentation_minimality`、`cubic_presentation_isLeast`。|[Metric](../StructureCompetition/CubicMenus/Metric.lean) 和 [Native](../StructureCompetition/CubicMenus/Native.lean) 对接 P2 的实范数、P3 谱及 P1 表示比较。满射连续且保留输入。实值菜单仅对确有非空菜单的表示比较，任意域宇宙的比较另列于前一定理。|
|08-CU-08 · 菜单定理 1|对所有上述中间紧测试集，j≥k 当且仅当最坏误差为零，j<k 当且仅当误差严格为正。单一策略有严格劣势当且仅当 2N>n。见 `normCut_zero_iff`、`cubic_threshold`、`cubic_strict_advantage`、`cubic_ball_sphere`。|[Exact](../StructureCompetition/CubicMenus/Exact.lean) 用闭集距离与紧测试集上的有限菜单最优性，含等号单策略成功。|

参数为零、保参适当性及有限目标紧性见 [08-CU-09](CUBE.zh.md)。单个切分的任意正阈值距离公式见 [08-CU-10](CLIP.zh.md)。后者给出最优矩阵，并不单独给出整个菜单的最坏情形。一般奇次的全空间扩展误差见 [08-P3-G](GLOBAL.zh.md)。

## 核验记录

公理入口为 [AxiomsCubic](AxiomsCubic.lean) 与 [AxiomsExtensions](AxiomsExtensions.lean)。联合机器结果见 [全局记录](../../../Monograph/FORMALIZATION_STATUS.md) 和 [逐模块报告](../../../Monograph/lean-audit.json)。此前针对系数稳定性的独立盲审早于本批源码。本页各项的[独立数学复核](CUBIC_REFEREE.zh.md) 已单列。后续全部表示的扩展误差与空菜单边界见 [08-FM-09](FINITE_MENUS.zh.md)，第四关另行登记。
