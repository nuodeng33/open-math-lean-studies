# P3 §5 分块组合

依据 084c682fdabdd61b3dacb44b6bfecb195a22f322 的 [MATRIX-POLYNOMIAL.md §5](../../MATRIX-POLYNOMIAL.md#ball-sphere-and-block-composition)。下列名称均在 StructureCompetition.MatrixPolynomial。取同一底域上的有限有序块，维数 dᵢ≥1，允许不同的奇次正首项多项式，距离为各块算子距离的最大值。R>0，δ≥0，菜单容量 j≥1。

|编号|结论|声明和依赖|
|---|---|---|
|08-P3-B1|逐块满射的乘积映射满足逐点开放的分量条件，有限乘积的鲁棒开集按坐标分解，矩阵情形的稳定核心等于鲁棒开集。实际分量、实际像及闭像都是乘积。|pi_openLocus、pi_robustLocus、pi_component_equiv、blockMap_loci、block_component_classification|
|08-P3-B2|最大度量下闭像距离不超过 δ 当且仅当逐坐标成立。分离样本与覆盖同基数时，标签与样本可一一配对。|pi_error_le_iff、block_error_classification、witness_of_separation、block_witness_exists|
|08-P3-B3|设 τᵢ 为闭区间扩张 δ 后覆盖 [−R,R] 的最小数。闭球所需数为各 C(dᵢ+τᵢ−1,dᵢ) 之积。非空块族的球面数从中减去各内点词数之积，每块 τᵢ≤2 取零，其他取 C(dᵢ+τᵢ−3,dᵢ)。|pi_witness、card_product_boundary、interior_word_count、block_error_curves、block_native_curves。后者直接表述 W_R 与 W_M。|
|08-P3-B4|同一多项式的 n 个有标号标量块在球上需 τⁿ 个策略。|labelled_scalar_channels|

球面减法的关键是任一没有端点字母的分离样本不可能与球面点共用标签。若某块 τ=1，唯一见证取左端点，因而该块没有内点词。有限乘积至少有一块触到边界才落在球面。

[独立数学审查](BLOCKS_REFEREE.zh.md) 未发现量词或边界错误。见 [公理目标](AxiomsExtensions.lean) 与 [联合复算](../../../Monograph/FORMALIZATION_STATUS.md)。独立盲审另列。
