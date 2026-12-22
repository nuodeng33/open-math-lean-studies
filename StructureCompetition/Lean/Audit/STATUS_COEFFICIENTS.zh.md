# 第八章 · 锐界族的系数稳定性

原文定位为 [MATRIX-POLYNOMIAL §3](../../MATRIX-POLYNOMIAL.md#3-sharp-degree-bound-and-stability)，固定研究稿 084c682fdabdd61b3dacb44b6bfecb195a22f322 第 144–179 行。声明均在 `StructureCompetition.MatrixPolynomial`。矩阵域为实或复，球和误差使用算子范数。

## 量词和证明链

|编号|假设、结论与 Lean 声明|关键依赖|
|---|---|---|
|08-P3-C1|任意自然数 r≥1，所有充分小的正 ε 下原始积分多项式次数 2r−1 且 τ=r。见 `sharpPoly_natDegree`、`sharpPoly_small`，保留原有存在性入口。|[SharpDegreeBound](../StructureCompetition/MatrixPolynomial/SharpDegreeBound.lean) 中原函数、临界值次序和分离点，不取单独一个 ε 代替最终性。|
|08-P3-C2|次数 D 的正首项奇次多项式 P 若 τ=(D+1)/2，则有 D−1 个严格极值，导数根全实且互异。固定 D+1 个系数的欧氏邻域内保留次数、单性、顺序及所有原有的临界值严格比较。见 `max_tau_all_extrema`、`all_extrema_simple`、`extrema_and_values_nearby`、`preserve_strict_comparisons`。|[CoefficientSpace](../StructureCompetition/MatrixPolynomial/CoefficientSpace.lean) 的实系数向量与多项式互逆、联合连续性和极值夹逼，[CoefficientExtrema](../StructureCompetition/MatrixPolynomial/CoefficientExtrema.lean) 以导数次数穷尽根。|
|08-P3-C3|同上。存在开邻域 U、共同的 R>0、δ>0 和同一组分离点。每个系数向量 a∈U 唯一指定 Q，任意 L≥R 有 τ(Q)=τδ(Q,L)=τ(P)。见 `stable_witnesses`、`tauBall_sharp_from_witnesses`、`coefficient_stability`。|[CoefficientBands](../StructureCompetition/MatrixPolynomial/CoefficientBands.lean) 把扩大后的闭区间写成临界值的闭条件，保留每个排除关系，再用有限交和锐界。无穷两端单独处理。|
|08-P3-C4|在同一个 U、R、δ 上，对每个 Q、L≥R、任意矩阵阶 n 和预算 j≥1，若 j 小于 K=choose(n+τ−1,n) 则 δ<W_R，若 j≥K 则 W_R=0。对 C1 的每个充分小的 ε 可分别选取这些常数。见 `sharp_open_transition`、`sharp_family_stable`。|[CoefficientStability](../StructureCompetition/MatrixPolynomial/CoefficientStability.lean) 将上述见证与 `tauBall_zero_eq_of_saturated`、`W_le_iff_ball` 对接，含 r=1。|

不要求 U、R、δ 对所有 ε 共用。未将未饱和且临界值重合时 τ 的局部常值列为结论。主定理直接给原表示下界，在保持输入的连续满表示上的单调性另见 `Main.lean` 及稳定核心。没有推出任意表示扰动都保留分量。

## 核查依据

直接声明清单见 [AxiomsExtensions](AxiomsExtensions.lean)，逐文件记录见 [全局检查](../../../Monograph/lean-audit.json)。本批新增公开证明全部通过 Lean 4.37.1 的严格检查及从导入环境的内核重放，公理属于标准三项子集。语义独立审查见 [临界值与极大闭像审查](P3_COEFF_MAX_REFEREE.zh.md)。独立复现见 [P3 盲审](P3_BLIND_FINAL.zh.md)。本页只登记 §3 及依赖，不包含 §4 三次族或 §5 全实线无穷误差。
