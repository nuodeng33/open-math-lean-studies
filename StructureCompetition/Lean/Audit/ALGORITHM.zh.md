# 决定最短菜单的搜索及比较次数

对应 084c682fdabdd61b3dacb44b6bfecb195a22f322 的 [CUBIC-MENUS §2 实施段](../../CUBIC-MENUS.md#implementing-a-feasibility-test)，联接 [有限菜单判据](FINITE_MENUS.zh.md)。本表内 Lean 声明都在 `StructureCompetition.CubicMenus`。n 是矩阵阶，j 是预算，b=2a³，a>0，固定实数 t≥1。对于正容差 w，允许误差恰为 w。若 w=0，单独使用严格带外计数。

|编号|精确结论与依赖|主要声明|
|---|---|---|
|08-ALG-1|任何增大的间隙保留原有的对手严格违反证书。最大可行左端点和从当前位置出发的最远可行下一点均存在，尚未到 n 时至少前进一格。|[Greedy](../StructureCompetition/CubicMenus/Greedy.lean) 的 `endViolation_mono`、`gapViolation_mono`、`startCut_ok`、`jump_ok`、`jump_progress`。|
|08-ALG-2|每一步至少越过任意可行竞争菜单中还未到达的第一个点。j 个位置足够当且仅当执行 j−1 跳后右端检验通过。|[GreedyProof](../StructureCompetition/CubicMenus/GreedyProof.lean) 的 `jump_passes_next`、`remaining_card`、`greedy_iff`、`cubic_greedy_iff`。|
|08-ALG-3|从左端起最多 n 跳即停，首次停止时实际列表长度恰为最小基数。对 w≥0、球面至闭球之间任意紧测试集，都输出满足误差要求的具体切分族，且对每个 j≥1 给出真实鲁棒误差是否≤w。|[Shortest](../StructureCompetition/CubicMenus/Shortest.lean) 的 `stopIndex_le_n`、`shortest_isLeast`、`optimalCuts_correct`。|
|08-ALG-4|连续导数恒等式成立于 u>0。后一步差非正时，所有更早步的差都不大于它。处理最后一步跨过极小点及 t=1。首个整数极小点由连续根 (pw/b)^(t/(t+1)) 两侧邻位截入搜索区间确定，含 p=0。|[Slope](../StructureCompetition/CubicMenus/Slope.lean) 的 `realCost_hasDerivAt`、`signCost_step`、`signCost_diff`、`slope_neg_iff`，以及 [FirstMin](../StructureCompetition/CubicMenus/FirstMin.lean) 的 `sign_min_bracket`、`firstMinBy_correct`。|
|08-ALG-5|g≥2 时，先在 [1,g−1] 分别取两个最早极小点 a,d。若 a+d≤g 直接使用，否则约束 u+v=g、g−d≤u≤a 并二分。原三角形上每组候选均受某个线段候选支配。|[PairMin](../StructureCompetition/CubicMenus/PairMin.lean) 的 `bind_diff`、`bind_optimal`、`pairMin_correct` 和 [Comparisons](../StructureCompetition/CubicMenus/Comparisons.lean) 的 `searchPair_correct`。|
|08-ALG-6|区间整数二分的比较次数至多为宽度加一的向上取整二进制对数。令 L=⌈log₂(n+1)⌉，单端点检验至多 L+1，单边至多 3L+1，间隙小于 2 不作质量比较。|[Bisection](../StructureCompetition/CubicMenus/Bisection.lean) 的 `lastTrue_correct`、`checkEnd_correct`、`checkEdge_correct`，及 [Search](../StructureCompetition/CubicMenus/Search.lean) 的 `chargedLast_correct`、`startBy_correct`、`jumpBy_correct`。|
|08-ALG-7|m 次实际跳转后计入初始位置，至多 (m+1)L(3L+1) 次质量比较。对预算 j≥1，最坏不超过 jL(3L+1)。正容差时返回成功恰等价于原问题 W_R≤w，若成功返回具体最短菜单。|[Solver](../StructureCompetition/CubicMenus/Solver.lean) 的 `runBy_correct`、`solveBy_spec`、`solveBy_correct`。每次标量比较涉及至多四个质量项。|

比较次数使用实数比较及初等运算的计费方式。整数控制操作与列表存取不计入质量比较，未给出任意代数数的位复杂度上界。`OracleCorrect` 规定所需的四类比较，`realOracle_correct` 证明实数语义能满足它。有理参数的可执行实现及与 Python 代码的核对另列。此处未使用 Python 运行输出作为 Lean 前提。

[逐文件公理检查](AxiomsCubic.lean) 及 [重放记录](../../../Monograph/lean-audit.json) 对应本批源代码，第三关与第四关尚待独立审计。
