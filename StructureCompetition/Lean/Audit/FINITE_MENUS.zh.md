# 第八章 · 三次族有限菜单的精确误差

固定原稿为 084c682fdabdd61b3dacb44b6bfecb195a22f322 的 [CUBIC-MENUS.md §2](../../CUBIC-MENUS.md#2-exact-finite-menu-optimization)。实对称或复 Hermitian，阶数 n≥1，实指数 t≥1，折叠高度 b≥0。对原映射 X↦X³−3a²X 要求 a>0，b=2a³。b=0 的切分族另有极限意义。K 为任意含单位球面且包含于闭单位球的紧集。每个策略承诺在选定菜单之后按目标选择，最坏目标与最优菜单的量词不交换。

以下文件均在 [CubicMenus](../StructureCompetition/CubicMenus) 中。表内声明完整前缀为 `StructureCompetition.CubicMenus.`。上游 [单切分最短距离](CLIP.zh.md)、[误差与真实分量的衔接](CUBIC.zh.md)、[极限和径向归约](LIMIT.zh.md) 共同给出矩阵模型。

## 台账

|编号|量词及结论|公开接口与依赖|
|---|---|---|
|08-FM-01|非负质量成本 φ(s)=max(s^(1/t)−b,0)^t 为凸函数，含 t=1、阈值及零质量。|[Excess](../StructureCompetition/CubicMenus/Excess.lean) 的 `excessMass_jensen`、`convexOn_excessMass`。用离散 Minkowski 直接证任意有限加权和。|
|08-FM-02|对递减非负质量向量，正总质量时均匀初段向量按相邻差分权重组合后等于原向量。任选保留长度 p，至少有一个末端原质量为正的初段具有不小于原来的尾部代价。|[Prefixes](../StructureCompetition/CubicMenus/Prefixes.lean) 的 `drop_sum`、`drop_total`、`weight_sum`、`prefix_reconstruct` 接 [Flatten](../StructureCompetition/CubicMenus/Flatten.lean) 的 `tailEnergy_le_prefix_average`、`flatten_tail`。|
|08-FM-03|设 w>0。长度 p+u 的平坦段要在保留 p 个位置后产生至少 w 的误差，最小质量是 F_p(u,w)=(p+u)(b+w u^(−1/t))^t。正误差给出 u≥1，最后一槽原质量非零。|[Cost](../StructureCompetition/CubicMenus/Cost.lean) 的 `signCost_le_iff`、`signCost_of_tail`、`tail_at_level`。|
|08-FM-04|任何单位球目标对非空菜单 T 各切分误差均≥w，则有最右或反射最左端点的单项检验成功，或某相邻 p<q 有正整数 u+v≤q−p 且 F_p(u,w)+F_{n−q}(v,w)≤1。|[Signs](../StructureCompetition/CubicMenus/Signs.lean) 的 `split_mass`、`highTail_energy`、`lowTail_energy` 与 [Necessity](../StructureCompetition/CubicMenus/Necessity.lean) 的 `two_tails_gapTest`、`extreme_or_adjacent`、`test_necessary`。异号末槽不能重合，非空菜单无需预设恰有两个活跃切分。|
|08-FM-05|每个成功的标量检验都产生实对角谱，满足单位球质量约束和全部已选切分的误差下界。单个单位球面目标可同时支配它。因此该检验与存在 K 中目标及固定菜单最坏误差≥w 双向等价。|[Sufficiency](../StructureCompetition/CubicMenus/Sufficiency.lean) 的 `flatWitness_of_test`、`flatWitness_matrix` 接 `normCut_radial_witness`、[Optimization](../StructureCompetition/CubicMenus/Optimization.lean) 的 `menuTest_iff_target`、`menuTest_iff_error`。|
|08-FM-06|固定菜单误差是所有成功端点或间隙测试的 w 与 0 的最大值。预算 j≥1 的最小误差是这些菜单值的最小值，取遍至多 j 个不同计数，鲁棒和稳定规则相同。|[Optimization](../StructureCompetition/CubicMenus/Optimization.lean) 的 `menuValue_isGreatest`、`menuCosts_finite`、`menuCosts_least`、`cubic_finite_optimization`。|
|08-FM-07|w>0 时要保证误差≤w，违反条件用相同的整数边界和严格质量不等式 <1。w=0 用 08-CU-06 至 08-CU-08。|[Strict](../StructureCompetition/CubicMenus/Strict.lean) 的 `menuViolation_iff`、`menuViolation_iff_error`、`W_le_iff_noViolation`。严格单调性和连续性分别用于两个方向。|
|08-FM-08|最坏目标可取为球面上的对角矩阵，至多两个不同的非零谱值。若最坏正误差的证书是内部间隙，则两个相邻切分的误差都等于最坏值。|[Balanced](../StructureCompetition/CubicMenus/Balanced.lean) 的 `menuValue_tight`、`gap_balanced`，以及 [Worst](../StructureCompetition/CubicMenus/Worst.lean) 的 `active_gap`、`worst_flat_spectrum`。零误差时单独选一个单位谱值。|
|08-FM-09|每个连续满射保持输入的表示、两种分量规则、任意正预算，都不可能降低上述最优值。原表示同时取到。|[Presentations](../StructureCompetition/CubicMenus/Presentations.lean) 的 `extendedW_empty`、`extendedW_finite`、`extended_cubic_minimality`、`all_presentations`。对所有合法菜单取扩展非负实数下确界，空菜单族的值为无穷。任意宇宙的逐表示下界及与原数据同宇宙的值集最小性分列。|

## 覆盖边界

自适应目标取整个输出闭包时，满射保证误差为零。若改为某个任意连续满表示自身的鲁棒分量像或稳定分量像，仍要核对稠密性。这里没有把这两个定义替换成总像。原映射的两种自适应值均已直接证明为零。

上述实数判据没有预设整数尾长的最优搜索，也没有由定理断言 Python 程序逐行正确。算法、比较代价、代数数的精确判号分别跟踪。机器检查以 [公理入口](AxiomsCubic.lean) 和 [逐文件证据](../../../Monograph/lean-audit.json) 为准。
