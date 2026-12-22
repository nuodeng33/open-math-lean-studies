# P2 · SYMMETRIC.md 验收总览

**主定理按原稿的数学结论完成四关核验。** 起点为 ef465471，盲审对应已推送的 bd25ca5eb430e0a52abbb394427ae9a545fcae9b。覆盖 n≥2 的实对称及复 Hermitian 矩阵，任意正整数预算，允许零槽。原始网络、有效原子、无向直线三种输入按各自的实际拓扑和连通分量处理。严格误差比较均在每个指定范数自己的单位球面上。

|核验|证据与限制|
|---|---|
|数学对应|[起点评审](P2_SOURCE_REVIEW.zh.md)、[原始薄矩形与误差](RAW_THIN.zh.md)、[原始方阵与微分](RAW_SQUARE.zh.md)、[适当商](LINE_QUOTIENT.zh.md)。下文按阶段记录，早期缺项由后续行更新。|
|内核|bd25ca5e 的 489 项 P2 公开声明通过。工作根已并入 StructureCompetition 与 Audit。当前导出清单见 [AxiomsSymmetric](AxiomsSymmetric.lean)，重放和逐项公理见 [机器报告](../../../Monograph/lean-audit.json)。|
|独立反驳|[审稿意见](P2_REFEREE.zh.md)。保留关于取向及测试集的原稿勘误。审查时指出的导数、算子范数和原始商拓扑项均已补入。|
|独立盲审和复现|[从原稿复算](P2_BLIND_FINAL.zh.md)。独立重建并重放 P2 导入闭包的 52 个本地模块，逐项复核 489 个目标及 1448 条声明记录。外部依赖使用锁定缓存。|

此后将盲审附录的四项推论纳入 [Corollaries](../StructureCompetition/Symmetric/Corollaries.lean)，并在 [RawSquareAnalytic](../StructureCompetition/Symmetric/RawSquareAnalytic.lean) 加入 5 个实解析补强声明。新增 9 项通过联合机验及另行[独立数学审查](P2_SUPPLEMENT_REFEREE.zh.md)和[独立重建](P2_SUPPLEMENT_BLIND.zh.md)。后者复建并重放 53 个模块，核对 498 条公开声明和 9 个额外外部目标。一般半代数、Hardt 和维数下降属于第七章。原稿的部分微分几何证明由局部截面或切锥证明替代，未据此宣称构造了完整流形图册。

## 历史阶段记录

原文取 research/mf25-function-field-abc 的 084c682fdabdd61b3dacb44b6bfecb195a22f322，和接手提交 ef46547192ec4ab98e44eccaa0b099f2951e1455 的该文件一致。精确位置见 [独立原稿评审](P2_SOURCE_REVIEW.zh.md)。分支工作根为 StructureCompetition.Symmetric 和 Audit.AxiomsSymmetric。保留原有两个已审根的边界。以下新声明均在 StructureCompetition.RankOneAtom 命名空间。实数与复数统一为 RCLike。

|编号与原稿|结论和约束|Lean 入口与主要依赖|状态|
|---|---|---|---|
|08-P2-00 §1 开头|零矩阵允许空分解，任意 Hermitian 的最少项数等于秩|least_budget ← range_effMap_eq_rankLocus|已机验|
|08-P2-01 §1 末句、§2 边界|单槽对相对像处处开放，零点在内，只有一个分量，其像是秩至多一。n≥1、t≥1 时该分量的两种误差的 t 次幂均为 1−1/n|robustLocus_one、one_component、one_component_output、one_component_errors ← schatten_m_eq_one_rpow|已机验|
|08-P2-02 §1 第 1 段及最大开放限制必要性|m≤n 时点开放必有输出秩等于非零槽数。2≤m≤n 时鲁棒开集恰为方向列独立的元组|closure_stratum → lift_stratum → open_inertia → open_rank_support → robust_no_zero → robust_full_rank；pivot_rank_drop → separating_pivot → local_section → robust_iff_full_rank，结合 raw_full_rank_iff 得 robust_iff_independent|已机验|
|08-P2-03 §1 闭像和私有目标|2≤m≤n 每个有序符号词的像是其满秩惯性层，闭像为 B_p；各 p 存在私有目标。不同符号词不能属于同一分量|fullCount_image、perm_of_weight、wordFiber_image、wordFiber_closure、private_signature、word_constant、word_embedding|已机验。由 wordFiber_pathConnected、component_classification、component_count 得分量双射及 2^m 计数|
|08-P2-04 §1 冗余槽|m>n 的鲁棒开集连通且闭像为全空间|square_dense → prepend_robust → replace_with_spare → joined_spare → spare_connected_dense → theorem1_spare → spare_output → spare_errors|已机验，待独立审查|
|08-P2-05 Raw|原始参数折叠连续满射，输出无损，秩满 m 当且仅当列独立且各权非零；n≥2 单槽在 (0,v≠0) 非开放|continuous_collapse、collapse_surjective、raw_range、raw_factor、raw_full_rank_iff、inactive_not_open|已机验。方阵单零权、双零权、方向分量和 m<n 范围反例待证|
|08-P2-06 Proper quotient|射影标记适当商、连通纤维及真实误差差别|待证单位迹投影模型、局部截面、分量覆盖|未完成，inactive_not_open 不能替代|
|08-P2-07 Largest restriction|稳定核心 M 的精确刻画和收缩|open_rank_support 已给必要秩条件；空槽的低秩小余项分配尚缺|进行中|
|08-P2-08 §2|Schatten 距离及误差、算子范数遗漏和所有范数严格差距|component_errors、component_schatten、component_opNorm、component_every_norm_gap、component_omission；单槽和冗余槽由 BoundaryErrors、Spare 衔接|有效模型三段已机验|

消元法以尾项和 T 的核中不被总和 Y 消灭的 u 为支点，取 (Yu)(Yu)* / (u*Yu)。余项核严格扩大。递归只要求在原点处连续并在相对邻域上右逆。这足以得到开放性，未引入光滑性假设。

## 新增证明和复核

- 08-P2-09。任意稠密细化，即使允许成员位于分量的闭包中，至少需要 m+1 个标签。dense_refinement_lower_bound 给出从 Fin (m+1) 的嵌入，无需假设细化族有限。dense_component_upper_bound 用实际分量达到该界。条件均为 2≤m≤n。
- 08-P2-10。effective_contractible 给出任意预算输入空间到零的收缩。private_neighborhood 给出每个签名的相对开私有邻域。unique_typical_cost 以最小预算水平集内点非空为定义，在 n≥2 时给出典型成本恰为 n。
- 08-P2-11。one_opNorm 和 one_schatten 直接在唯一实际分量族上证明 m=1 任意正菜单容量的误差。spare_all_menus 对 m>n 得所有实范数下零误差。
- 同符号词连通性用两侧同步换列。替换目标避开两个真子空间，各侧可以独立选正负，原子终点相同。m>n 从满秩尾部的稠密性出发。用备用槽复制当前原子，交换备用槽和目标槽后变化自由槽，换回即可翻号。经路径连接的稠密子集推出连通，不主张整个开集都由这些显式路径覆盖。

[原稿审查](P2_SOURCE_REVIEW.zh.md) 记录接手时的缺项。[独立盲审及重建](REVIEW_EFFECTIVE_1_TO_N.zh.md) 审查到 FramePaths、ComponentErrors 的 172 项快照，限于 1≤m≤n 有效模型。盲审提出的单槽算子范数等声明缺口已在 BoundaryErrors 补入，尚未经第二次盲审。Spare 的冗余槽结论以及原始参数等不在该盲审范围。当时全 P2 尚未验收。

## 第三轮 · 支集、原始表示与射影标记

更新第 08-P2-05 至 07 项。以下相对于同一固定原稿，优先于上方历史缺项，仍须独立审查。

|编号与行号|量词、对象与结论|主要声明及依赖|边界|
|---|---|---|---|
|08-P2-M1 · 158–184|m≤n 时 M=O，恰为非零槽方向线性无关的点。第一次 Glaeser 细化即稳定。|support_rank_iff_independent、zero_exact_lifting、supportLift_of_exact、exactSupport_open、stableCore_iff_active_independent、glaeser_stabilizes_one|全零输入由谱项一致小量控制。非零头部用消元降低预算。未假设谱基连续可选。|
|08-P2-M2 · 185–193|m≤n 时 M 可缩且像为全秩上界集。n≥2 任意 m 时 M 连通且所有正容量稳定菜单误差等于自适应误差。|smul_exactSupport、stableCore_contractible、stableCore_image、stableCore_connected、stable_menu_eq_adaptive、stable_menu_any_norm|m>n 只用稠密鲁棒连通子集推出连通性，不外推支集判据。|
|08-P2-RT · 88–99、121–133|m<n 鲁棒开放等价于列独立且所有权非零。2≤m<n 对应实际分量与有效分量双射，闭像和全部误差一致。|raw_robust_independent、raw_thin_inactive_not_open、raw_thin_robust_iff、raw_thin_components、raw_thin_errors|依赖列仅排除鲁棒开放，未扩大为所有依赖点的逐点非开放。|
|08-P2-RS · 100–122|方阵鲁棒开放当且仅当列独立且至多一零权。n≥1 实数两定向分量，复数一个分量，每个分量包含每个非奇异目标的一次实现且闭像为全空间。|raw_square_local_section、raw_square_not_open_of_two_zeros、raw_square_robust_iff、raw_square_real_components、raw_square_complex_component_count、raw_square_full_output|单零权用局部截面，双零权用交换扰动和伴随矩阵消元。这给出拓扑结论，微分满射另列。|
|08-P2-RO · 119–121|1≤n≤m 时原始表示存在闭像全空间的分量，任意实范数、正容量菜单误差均零。|raw_component_step、raw_square_exists_full_output、raw_exists_full_output、raw_all_menus|只要求一个分量，未声称原始模型在冗余预算下的全部分量分类。|
|08-P2-LP · 134–155|单位迹秩一投影表示无向线，单槽模型同胚于包含实际列像的关联空间。n>0 的乘积投影适当、满、商、各纤维道路连通。n≥2 且 m>0 时非开。|lineOf_eq_iff、lineIncidenceHomeomorph、lineCollapse_proper、lineCollapse_quotient、lineCollapse_fiber_pathConnected、lineCollapse_not_open|以 storeLines_robust_iff 转移非零向量的开放商。|
|08-P2-LT · 151–155|2≤m<n 时上层与有效层的分量及闭像族一致，Schatten 严格优势保留。|lineThinHomeomorph、line_thin_components、line_thin_outputs_eq、line_thin_errors、line_thin_schatten_gap|方阵的完整反例另由 LineSquare 衔接。|

## 第四轮 · 真实指标和适当商反例

以下入口统一在 StructureCompetition.RankOneAtom。数学范围由 084c682fdabdd61b3dacb44b6bfecb195a22f322 的 SYMMETRIC.md 确定。[第三关独立审查](P2_REFEREE.zh.md) 包括 p2h 快照及报告列出的两项增量，另有 [矩形与范数接口](RAW_THIN.zh.md)、[直线商](LINE_QUOTIENT.zh.md) 作者记录。

|编号|原文、命题与实测范围|Lean 入口及依赖|
|---|---|---|
|08-P2-N1|§1–2，n≥2、m≥1，真实 W_R、W_M、W_inf_R、W_inf_M 与目标闭像误差之间的全预算关系。换范数时同步更换单位球面和度量。|robust_norm_menus、stable_norm_menus、effective_native_summary、effective_native_schatten、effective_native_schatten_gap_iff|
|08-P2-N2|§2，所有 j≥1 的算子范数误差曲线，原稿单槽例外与真实欧氏算子范数相接。所有实范数均有严格优势当且仅当 m=n 且 j≤n。|opNormHerm_eq_euclidean、opNormHerm_eq_l2Operator、effective_matrix_opNorm、effective_native_every_norm_gap_iff|
|08-P2-N3|§1，第 132–157 行。原始到有效投影在 n>0 时为商映射，任一保留方向的零权槽阻止开放。方阵上，保留直线到有效原子的投影为适当连通纤维商，鲁棒集合严格改变。|collapse_quotient、collapse_not_open_at、line_square_strict_robust、line_square_counterexample|
|08-P2-N4|第 140–157 行，n≥2、j≥1。单位球面上，方阵适当商提升后的 W_R(j) 为零，低于原误差当且仅当 j≤n，双方自适应均为零。2≤m<n 三种政策误差相同。|proper_counterexample_native、three_policies_thin、retained_policies_full、line_all_menus|
|08-P2-N5|第 45–57、100–104 行，固定非零权重时的导数像，满列秩输出的秩层实切锥与其正交补块条件，原始方阵变量的导数满射充要。|fderiv_fixedWeightMap_apply、fderiv_fixedWeightMap_range、signed_frame_tangent、tangentConeAt_rankLocus、fderiv_raw_square_surjective_iff|

审查指出的单零权导数、算子范数同一性和原始投影商拓扑已分别补入。**测试集的限定不可省略**。固定误差严格为正在所选范数单位球面上证明，若改为任意紧集，取单点零集就不成立。原稿取向结论按每个实取向分别表述。切锥证明不宣称完成一般流形图册理论。直线提升的开放性经开放满射证明，不假设射影坐标可全局连续选向量。
