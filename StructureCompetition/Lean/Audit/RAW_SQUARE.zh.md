# P2 原始方阵参数与签名标架的微分

2026-12-22。本页核对 [SYMMETRIC.md](../../SYMMETRIC.md) 第 46–58、62–64、88–121、126–131 行，基准为研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322`，原稿 Git blob 为 `2674247e30747a8024a8df0cd427c6ca4731fac2`。专用工作树内的原稿与此 blob 相同。以下 Lean 名称均在 `StructureCompetition.RankOneAtom` 中。

## 验收对象

原始参数是有序元组 $P=((a_i,v_i))_{i=1}^m$，拓扑为 $\mathbb R\times\mathbb F^n$ 的有限乘积拓扑。记 $X=[v_i]$、$D=\operatorname{diag}(a_i)$，则 $f(P)=XDX^*$。零权列保留其向量。实对称与复 Hermitian 两种输出都作为实向量空间，所有微分均取实 Fréchet 微分。

| 编号及原稿行号 | 声明与结论 | 关键上游 |
|---|---|---|
| P2-S06a · 96–104 | [RawSquare](../StructureCompetition/Symmetric/RawSquare.lean) 的 `raw_square_local_section`、`raw_square_open`、`raw_square_robust`。独立方阵且除指定列 $k$ 外权均非零时，有基点连续的局部截面，保持第 $k$ 列方向不动。 | RawAndQuotient 的 `raw_factor` 及 Elimination 的枢轴公式 |
| P2-S06b · 111–121、126–131 | [RawSquareObstruction](../StructureCompetition/Symmetric/RawSquareObstruction.lean) 的 `raw_square_not_open_of_two_zeros`、`raw_square_open_iff`、`raw_square_robust_iff`。在独立方阵上，点开放当且仅当至多一项权为零。在任意方阵上，鲁棒开放当且仅当列独立且至多一项权为零。 | RawSquare、RawThin 的 `raw_robust_independent` |
| P2-S06c · 62–64、105–111 | [RawSquarePaths](../StructureCompetition/Symmetric/RawSquarePaths.lean) 的 `raw_square_join_or_reverse`、`raw_square_join_complex`、`rawReverse_output`。任选一列，任意两个鲁棒点可以在第二个点至多翻转该列后连通，输出不变。复数域不需翻转。 | RawSquareObstruction、FramePaths 的 `common_outside`、`choose_segment`、`replace_independent` |
| P2-S06d · 105–111 | [RawSquareComponents](../StructureCompetition/Symmetric/RawSquareComponents.lean) 的 `raw_square_full_rank_dense`、`raw_square_dense`、`raw_square_component_image`、`raw_square_nonsingular_mem`、`raw_square_full_output`。全活跃独立点稠密，每个分量的实际像等于鲁棒点的联合像，包含所有非奇异自伴矩阵，每个闭像为全空间。 | RawSquarePaths、RawThin 的原始闭像定义 |
| P2-S06e · 105–111 | [RawSquareOrientation](../StructureCompetition/Symmetric/RawSquareOrientation.lean) 的 `raw_square_real_components`、`raw_square_real_component_count`、`raw_square_complex_pathConnected`、`raw_square_complex_component_count`、`raw_square_errors`。实分量与行列式正负号一一对应，复分量恰一个。对任意实范数，自适应误差和任意正菜单预算的误差均为零。 | RawSquareComponents、RawThinErrors 的 `raw_errors_of_full_output` |
| P2-S03a · 46–53 | [RawSquareDerivative](../StructureCompetition/Symmetric/RawSquareDerivative.lean) 的 `fderiv_fixedWeightMap_apply`、`fderiv_rawMap_apply`。固定权的导数为 $ZDX^*+XDZ^*$，任意权列联合变动还多 $X\operatorname{diag}(b)X^*$。 | RawAndQuotient 的因式分解、Mathlib 双线性映射微分 |
| P2-S03b · 46–53 | [RawSquareTangent](../StructureCompetition/Symmetric/RawSquareTangent.lean) 的 `fderiv_fixedWeightMap_range`、`fderiv_fixedWeightMap_range_block`。所有实权非零时，导数像恰由 $\ker X^*$ 上压缩为零的自伴矩阵组成。若 $\operatorname{range}U=\ker X^*$，则压缩条件等价于 $U^*HU=0$。 | RawSquareDerivative、线性映射的值域分裂 |
| P2-S03c · 53–58 | [RawSquareRankCone](../StructureCompetition/Symmetric/RawSquareRankCone.lean) 的 `tangentConeAt_rankLocus`、`exact_rank_eventually`、`tangentConeAt_exact_rank`、`signed_frame_tangent`。满列秩及非零权下，导数像等于精确秩 $m$ 层的实际 `tangentConeAt ℝ`，也是秩至多 $m$ 集的切锥，因而是实线性空间。 | RawSquareTangent、Mathlib 切锥映射定理、满秩分解 |
| P2-S06f · 101–104 | [RawSquareSubmersion](../StructureCompetition/Symmetric/RawSquareSubmersion.lean) 的 `raw_square_tangent_lift`、`fderiv_raw_square_surjective`、`fderiv_raw_square_surjective_iff`。微分满射恰在原始方阵的鲁棒点成立。任意一阶目标都能保持每个初始非零权的一阶变动为零。 | RawSquareTangent 的显式列变动解、RawSquareObstruction |
| P2-S06g · 101–104 | [RawSquareAnalytic](../StructureCompetition/Symmetric/RawSquareAnalytic.lean) 的 `contDiff_rawMap`、`contDiff_fixedWeightMap`、`raw_square_submersion_chart`、`raw_square_analytic_section`。在每个鲁棒点 $P$，解析坐标图把原始和映射化为 $H\times\ker Df_P$ 上的第一投影，逆图在对应点实解析。解析局部截面通过 $P$，并在邻域内保持其原分量。 | RawSquareSubmersion、Mathlib 实解析逆函数定理 |

原稿假设 $n\ge 2$。实际分量与其闭像的结果只用 $n\ge1$。鲁棒判据和微分满射判据使用 `Set.Subsingleton` 表示零权指标集至多有一个元素，因而覆盖空标架。点开放等价式保留列独立假设，不能从中直接推出依赖点处的点开放性结论。

## 证明差异与语义审查

1. 局部截面先在 $X$ 的对偶列上逐项消元。剩余算子消去除 $k$ 以外全部对偶列，依自伴性只能是 $v_kv_k^*$ 的实倍数。所有除法仅用于非零枢轴。这条证明不依赖后续微分计算。另有解析逆函数定理给出的局部乘积坐标。
2. 双零反例只扰动零权指标 $i,j$ 的两个对称位置，允许其余权任意，扰动后的矩阵也可以奇异。以原标架为坐标，设附近标架为 $B$，$A=\operatorname{adj}(B)$。若 $B D' B^*=D+t(E_{ij}+E_{ji})$ 且 $t\ne0$，左乘 $A$ 后消去两等式中的公共因子，得到 $A_{ii}\overline{B_{ii}}-A_{ij}\overline{B_{ji}}=0$。该连续量在 $B=I$ 时为一，所以存在同一个邻域排除所有非零 $t$。这避免对扰动目标求逆，覆盖活跃块为空的情形。
3. 路径构造先消除唯一可能的零权，再逐项改权。标架逐列同步，保留一列吸收符号差。三次初等剪切形成四分之一转，两次这样的转动同时翻转两列。复数情形还可沿 $e^{i\pi t}$ 改变最后一列的符号。实分量内行列式符号由介值定理保持。原稿 105–111 行的“每个分量含有所有独立标架”需限定为该定向的标架。翻转一列只保证输出相同，不能在实可逆标架内部连续改变定向。
4. 微分像使用任意实非零权，含所有符号选择。对 $W=XD$ 取 $WLW=W$，列变动 $Z=(H-\tfrac12 WLH)L^*$ 给出 $ZW^*+WZ^*=H-(I-WL)H(I-WL)^*$。独立标架处，切锥的另一包含通过核向量证明。若极限变动将核向量送出原值域，将该变动与原值域的一组基同时微扰会在秩至多 $m$ 的矩阵值域中得到 $m+1$ 个独立向量，矛盾。这里未使用 Schur 补公式，也未将切空间等同于预设的候选块。
5. 原始点、有效槽和标架是不同对象。固定权微分计算针对 $X\mapsto XDX^*$。有效原子和映射的相对开放性另由 Elimination 的局部截面证明，未在含零顶点的原子锥上预设光滑结构。

## 验证范围

2026-12-22 在 WSL Ubuntu 的独立工程用 Lean 4.37.1（`6be762c4573d467cf3159beda61a8e74cc269a36`）与固定 Mathlib（`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`）复验。项目自身从空输出目录重建，复用既有依赖构建缓存。九个依赖包的提交与清单一致，受跟踪文件无改动。

- `lake build` 以 RawSquareOrientation、RawSquareRankCone、RawSquareSubmersion 和 RawSquareAnalytic 为入口覆盖十个模块。每个源码都另经 `lake env lean --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false` 检查，未报错或警告。十份源码均与专用工作树逐字节相同。
- 使用工程 `verify.py` 的声明匹配、限制词检查和结果校验，对上述模块的 57 个公开定理与引理逐项执行 `#print axioms`，均只依赖 `propext`、`Classical.choice`、`Quot.sound`。显式传入十个模块给 `lake env leanchecker -v`，十个模块全部重放成功。
- 本页记录本组证明及其作者自查。全工程根构建、独立审查和盲审由项目总台账另记。
