# P2 · SYMMETRIC.md 工作状态

原文取 research/mf25-function-field-abc 的 084c682fdabdd61b3dacb44b6bfecb195a22f322，和接手提交 ef46547192ec4ab98e44eccaa0b099f2951e1455 的该文件一致。精确位置见 [独立原稿评审](P2_SOURCE_REVIEW.zh.md)。分支工作根为 StructureCompetition.Symmetric 和 Audit.AxiomsSymmetric。保留原有两个已审根的边界。以下新声明均在 StructureCompetition.RankOneAtom 命名空间。实数与复数统一为 RCLike。

|编号与原稿|结论和约束|Lean 入口与主要依赖|状态|
|---|---|---|---|
|08-P2-00 §1 开头|零矩阵允许空分解，任意 Hermitian 的最少项数等于秩|least_budget ← range_effMap_eq_rankLocus|已机验|
|08-P2-01 §1 末句、§2 边界|单槽对相对像处处开放，零点在内，只有一个分量，其像是秩至多一。n≥1、t≥1 时该分量的两种误差的 t 次幂均为 1−1/n|robustLocus_one、one_component、one_component_output、one_component_errors ← schatten_m_eq_one_rpow|已机验|
|08-P2-02 §1 第 1 段及最大开放限制必要性|m≤n 时点开放必有输出秩等于非零槽数。2≤m≤n 时鲁棒开集恰为方向列独立的元组|closure_stratum → lift_stratum → open_inertia → open_rank_support → robust_no_zero → robust_full_rank；pivot_rank_drop → separating_pivot → local_section → robust_iff_full_rank，结合 raw_full_rank_iff 得 robust_iff_independent|已机验|
|08-P2-03 §1 闭像和私有目标|2≤m≤n 每个有序符号词的像是其满秩惯性层，闭像为 B_p；各 p 存在私有目标。不同符号词不能属于同一分量|fullCount_image、perm_of_weight、wordFiber_image、wordFiber_closure、private_signature、word_constant、word_embedding|已机验。尚缺同词连通，不能直接称分量双射|
|08-P2-04 §1 冗余槽|m>n 的鲁棒开集连通且闭像为全空间|待证基槽块覆盖、连通、稠密，再接 schatten_m_gt_n|未完成|
|08-P2-05 Raw|原始参数折叠连续满射，输出无损，秩满 m 当且仅当列独立且各权非零；n≥2 单槽在 (0,v≠0) 非开放|continuous_collapse、collapse_surjective、raw_range、raw_factor、raw_full_rank_iff、inactive_not_open|已机验。方阵单零权、双零权、方向分量和 m<n 范围反例待证|
|08-P2-06 Proper quotient|射影标记适当商、连通纤维及真实误差差别|待证单位迹投影模型、局部截面、分量覆盖|未完成，inactive_not_open 不能替代|
|08-P2-07 Largest restriction|稳定核心 M 的精确刻画和收缩|open_rank_support 已给必要秩条件；空槽的低秩小余项分配尚缺|进行中|
|08-P2-08 §2|Schatten 距离及误差、算子范数遗漏和所有范数严格差距|继承 SchattenNorm.lean，见逐声明公理记录。签名族与组件族必须对接|一般情形未完成。单槽用 08-P2-01|

消元法以尾项和 T 的核中不被总和 Y 消灭的 u 为支点，取 (Yu)(Yu)* / (u*Yu)。余项核严格扩大。递归只要求在原点处连续并在相对邻域上右逆。这足以得到开放性，未引入光滑性假设。

本轮做了数学对照和构建检查。独立原稿评审覆盖交接前三个模块，没有独立审阅新增 Lean 代码，也没有完成独立盲审。完整 P2 仍在进行中。
