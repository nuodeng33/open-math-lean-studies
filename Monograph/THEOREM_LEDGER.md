# 首批命题台账

[来源索引](SOURCE_INDEX.md) 给出 R、F、S、H 的完整固定提交。R/M 是 R 的 `MultiplicationBudget/`，R/G 是其中 `general-degree/`，R/C 是 R 的 `StructureCompetition/`，S/A 是 S 的 `MultiplicationBudget/degree32/synthesis/`，L 为 R 的 `MatrixFormal/MatrixCertificates/`。下表省略文稿扩展名。历史 Lean 状态限于各自快照，后续 P2 补充以专项审计记录为准。其余候选从索引拆分，不能据标题判断已证。

状态列依次为工作进度、公理检查、独立数学审计与盲审。未查表示本表未重放，标准三项表示 `[propext, Classical.choice, Quot.sound]`，待审表示两项独立检查均未验收。

MF-25 从 $1,X$ 起步，实线性组合免费，计非标量乘法，允许中间升次与抵消。$d(m)$ 按确切目标次数输出取欧氏闭包，$D(m)$ 为代数边界。实代数差距 $g(m)=D(m)-d(m)$ 与亏损 $Δ(m)=m²-d(m)$ 分开。R/G AFTER-678.zh 是研究提纲。

## 第 1 至 5 章

|编号|来源|陈述与范围|Lean 声明|依赖与未证义务|状态|
|---|---|---|---|---|---|
|01-30|R/M README 导言，L Degree30Result:10–15|任意实 30 次多项式最小成本为 6。|`MultiplicationBudget.minimal_cost_degree_thirty`|精确构造、31 行局部证书与五门下界|已机验 / 标准三项子集 / [核心盲审](Audit/FOUNDATIONS_BLIND.zh.md)通过|
|01-31|L MultiplicationDegree31Border:217–224|实 31 次多项式最小成本为 7，其 33 维系数向量在六门确切 32 次输出的闭包。|`MultiplicationBudget.degree31_cost_and_ambient_closure`|精确成本见 01-31-exact，另有 `MultiplicationBudget.degree31_comparison`|已机验 / 标准三项子集 / [核心盲审](Audit/FOUNDATIONS_BLIND.zh.md)通过|
|01-D|R/M README 导言，L MultiplicationDichotomy:9–70|实同次 $d(6)∈{30,32}$，且 $d(6)=32$ 当且仅当六门同次像在 32 次稠密。|`MultiplicationBudget.dSix_eq_thirty_or_thirty_two`，`MultiplicationBudget.dSix_eq_thirty_two_iff`|01-30、六门缺 31、超过 32 不稠密及最大值定义|已机验 / 标准三项子集 / [核心盲审](Audit/FOUNDATIONS_BLIND.zh.md)通过|
|01-E|R/M README §The real clause，L Degree31AmbientClosure:63|65 个实系数的全输出环境中，次数至多 31 的多项式均属六门像欧氏闭包。|`MultiplicationBudget.FullRealClosure.degree_le31_mem_euclidean`|嵌入与补零，未确定最大值|已机验 / 标准三项子集 / [核心盲审](Audit/FOUNDATIONS_BLIND.zh.md)通过|
|01-Z|同上，L Degree31AmbientClosure:106|同一环境中，次数至多 32 的实多项式均属六门像实 Zariski 闭包。|`MultiplicationBudget.FullRealClosure.degree_le32_mem_zariski`|非空欧氏开像与多项式消去，不推出 01-D 右支|已机验 / 标准三项子集 / [核心盲审](Audit/FOUNDATIONS_BLIND.zh.md)通过|
|01-31-exact|R/M degree30/manuscript.tex 第 162–167 行|每个恰 31 次实多项式的最小成本为 7。|`MultiplicationBudget.minimal_cost_degree_thirty_one`|01-30、除 X 的余式和六门缺次|已机验 / 标准三项子集 / [核心盲审](Audit/FOUNDATIONS_BLIND.zh.md)通过|
|02-Q|S/A a-quadric-infinity 导言、§1|一般高标签及 $K>0,a,b$，原文 $Tpq(pq−2T)(3b−S₁₃)disc(C)≠0$。仅计 $E₀$ 至修正后的 $E₃$，一般有 22 个不同复解。判别式正时实指数和 −4 且至少四个鞍点，负时两分量各 −1 且各至少一个鞍点。|仅局部 `MF25.AQuadricInfinity.factor_u`、`MF25.AQuadricInfinity.factor_w`|位移七行、无穷远排除、交数和 Hessian。缺计数与指数证明，不外推至完整 A 图|进行中 / 未查 / 待审|
|03-R|R/G REFLECTION-RANK 导言、§4|特征零、32 次有序 B 反射束的一般偶目标上，每个仿射偶原像的九个活动奇列独立，加自由线性读出后奇秩为十。|待建|两次除法、例外关联维数及交集相容性，不含无穷远|未开始 / — / 待审|
|04-B|R/G PAIR-CHARTS §§1–2、PAIR-B-BOUND §§1–3|任意固定紧集内首一中心化 (20,12) 对，在五门共同程序各自次数上限下，原始对距离 $j_B$ 满足 $cη≤j_B≤C√η$。$η$ 为原始留数绝对值加校正后式 (2) 前的圆周最小残差，常数在紧集上一致为正。|待建|校正第 15 系数、射影无穷点与逆构造|未开始 / — / 待审|
|04-U|R/G DROP-UNION 导言、§3|若能以三类主导历史实际末 8 维空间族的紧并填充该降次球，则 B 的普通复次数为奇数。|待建|DROP-FLAG §§1–5、DROP-B §§1–4、相对 Euler 障碍，未肯定填充或奇偶性|未开始 / — / 待审|
|05-T|R/G GENERAL-TAPERED 导言、§§1–5|存在常数 $C$ 使每个充分大的整数 $m$，每个次数至多 $m²−m²/(t+log₂ t)−Cm²/t²$ 的实多项式都能精确以至多 $m$ 门计算，$t=log₂m$。|`MultiplicationBudget.TaperedConstruction.exact_through`|分层链、逆函数定理、预算与次数估计，C=48|核验重放 / 标准三项 / [三审](Audit/TAPERED_CONSTRUCTION_REFEREE.zh.md)及[独立复现](Audit/TAPERED_CONSTRUCTION_BLIND.zh.md)通过|
|05-D|R/G SECOND-TERM 式 (1)|无中间次数限制的实同次模型，$m→∞$ 时 $Δ(m)=m²/t−m²log₂(t)/t²+O(m²/t²)$。|`MultiplicationBudget.TaperedConstruction.two_term_iff_reverse`|05-T 给亏损上界，反向需独立输出与抽样链|前向与等价已机验 / 标准三项 / 原始反向待证|
|05-R|R/G SEGMENT-TRANSFER 导言及 R/G README|同模型 $liminf_{m→∞}(m²/Δ(m)−t−log₂ t)>0.61$。|待建|TRANSFER-FRONT §§1–2、全长链及 $R≤d(m)$，余项极限未定|未开始 / — / 待审|
|05-K|R/G KHAN-SIEVE 导言、§4|任意 $m≥10$ 且 $r≥m(m−1)$，同次可达集上有非零有理多项式恒等式，从而 $d(m)<m(m−1)$。|`MultiplicationBudget.KhanBounds.rational_obstruction` 覆盖 14 门起|Khan 计数法与本稿加强，10–13 门整数筛完整性和可靠性待证|部分完成 / 标准子集 / 14 门起四关通过|
|01-T|L Taylor32Target:7、Taylor32Cost:18 起|实指数函数在 0 处截到 32 次的 Taylor 多项式最小乘法成本为 6。|`MultiplicationBudget.Taylor32.exact_cost`|归一化、严格区间证书、六门构造和五门下界|已机验 / 标准三项子集 / [核心盲审](Audit/FOUNDATIONS_BLIND.zh.md)通过|
|01-ABC|L MultiplicationClassifyResult 末两定理|实同次 $d(6)=32$ 当且仅当所有最高系数非零的 33 维实向量均在三类主导输出并的闭包中。|`MultiplicationBudget.Classify32.dSix_eq_32_iff_three_charts`|01-D、薄代数片剔除见 `MultiplicationBudget.Classify32.cover_with_hypersurface`，各图保留 35 个实权重，未判定联合稠密|已机验 / 标准三项子集 / [核心盲审](Audit/FOUNDATIONS_BLIND.zh.md)通过|
|01-J|L MultiplicationRank32Open 末定理|对每个保留形状，系数映射像是参数零点像的邻域。|`MultiplicationBudget.Rank32.all_coefficient_images_open`|三个模 101 的 Jacobian 单位证书、实提升与插值坐标。全 35 权重导数秩见 `MultiplicationBudget.Rank32.full_jacobian_rank`|已机验 / 标准三项子集 / [核心盲审](Audit/FOUNDATIONS_BLIND.zh.md)通过|

## 第 6 章，预算缺口的条件等价

来源 R/G `TYPICAL-COST` §§1–3，第 139–168 行。新模块为 [LocalConvexity.lean](Lean/LocalConvexity.lean)。$G(m,r)$ 表示确切 $r$ 次目标中，预算 $m$ 的同次输出相对闭包有非空补集。$G_i=G(i,12i−40)$，$ε_i=1_{G_i}$。抽象层的 `Gap` 允许任意命题族。在[连接层](Legacy4371/Connections/LocalConvexityBridge.lean) 以实际同次像相对闭包在非零首项子空间中的补集作定义。`MF25.LocalConvexity.Circuits.inputs_iff` 将下列共同输入等价缩减到七、八门五项义务，见依赖图。

共同输入 `MF25.LocalConvexity.Inputs` 为各 $5≤m≤8$ 的 $d(m)$ 都是最大无缺口次数，20、30、42、55 在各自预算下无缺口，六门 31 与七门 43 有缺口，每个 $r>12m−40$ 有缺口。没有假设全部较低次数无缺口。各输入来源见 [依赖图](DEPENDENCY_GRAPH.md)。

|编号|陈述|Lean 声明|依赖与剩余义务|状态|
|---|---|---|---|---|
|06-B|任意命题 $P$，$P$ 成立且指标为 1，或 $P$ 不成立且指标为 0。|`MF25.LocalConvexity.bit_spec`|指标定义与经典判定|进行中 / 标准三项 / 待审|
|06-M|任意预算有最大无缺口次数，若 lo 无缺口、hi 以上均有缺口、严格中间次数均有缺口，则最大次数为 hi 减去 (hi−lo) 乘 hi 缺口指标。|`MF25.LocalConvexity.two_candidates`|06-B，未要求向下封闭|进行中 / 标准三项 / 待审|
|06-D|共同输入下 $(d(5),d(6),d(7),d(8))=(20,32−2ε₆,44−2ε₇,56−ε₈)$。|`MF25.LocalConvexity.degrees`|06-M，见真实模型的七、八门剩余条件|条件完成 / 标准三项 / 待审|
|06-F|共同输入下 $2d(6)≤d(5)+d(7)$ 当且仅当 $2ε₆≥ε₇$，也等价于 $G₇⇒G₆$。|`MF25.LocalConvexity.first_iff`|06-D，见真实模型的七、八门剩余条件|条件完成 / 标准三项 / 待审|
|06-S|共同输入下 $2d(7)≤d(6)+d(8)$ 当且仅当 $4ε₇≥2ε₆+ε₈$，也等价于 $(G₆∨G₈)⇒G₇$。|`MF25.LocalConvexity.second_iff`|06-D，见真实模型的七、八门剩余条件|条件完成 / 标准三项 / 待审|
|06-I|共同输入下两式同时成立当且仅当 $ε₆=ε₇≥ε₈$。|`MF25.LocalConvexity.simultaneous_iff`|06-F、06-S，见真实模型的七、八门剩余条件|条件完成 / 标准三项 / 待审|
|06-T|共同输入下两式同时成立当且仅当后三个预算值组成 (32,44,56)、(30,42,56)、(30,42,55) 之一。|`MF25.LocalConvexity.triples_iff`|06-D，见真实模型的七、八门剩余条件|条件完成 / 标准三项 / 待审|
|06-Q|R/G QUARTIC-COMPETITION §§1–2。在中心化首一 56 次约化空间先取全闭包，固定高块和三次项 $x$，全主导闭包的距离对四次项取上确界，等于 $min(e_H(x),e_L(x))$，其中 $H$ 为 21 水平族投影，$L$ 为 11 变斜率族闭包，$e_L$ 同取四次项上确界。|待建|水平自由性、全部 32 历史穷尽及无界逼近，缺口区间是否重叠未定|未开始 / — / 待审|

## 第 7 至 10 章

$X$ 为有限维实赋范空间，$P$ 为非空半代数空间，$f:P→X$ 为连续半代数映射，$L$ 为其像闭包，$R_f$ 为相对 $L$ 的逐点开放集合在 $P$ 中的内部。菜单允许一至 $j$ 个策略，$W_j$ 先选菜单再取非空紧测试集上的最坏距离，$W_∞$ 使用全像闭包。

P2 的 $n≥2$，实对称或复 Hermitian，实向量空间拓扑。有效输入为 $m$ 个允许零的秩至多一原子，输出为和。原始输入保留每项实权与列向量。$B_p$ 表示正负惯性指数分别不超过 $p,m−p$ 的输出集合。

|编号|来源|陈述与范围|Lean 声明|依赖与剩余义务|状态|
|---|---|---|---|---|---|
|07-C|R/C INTRINSIC §2 定理 1|半代数参数、连续半代数输出，稳健分量有限、开、路连通，闭输出覆盖。任意策略族逐菜单满足误差比较。|`StructureCompetition.SemiGeometry.attainability`、`maximal_strategies`|07-QE、07-S、曲线选择、投影相对开放和原组件定理|已机验 / 标准子集 / 四关通过|
|07-G|R/C STABLE-CORE §1|以原闭像 L 为底，Glaeser 迭代到其维数即稳定并等于最大开放限制 M。|`StructureCompetition.SemiGeometry.stabilization`、`stable_cover`|07-C、线性投影维数、相对内部、初始与逐轮严格降维|已机验 / 标准子集 / 四关通过|
|08-R|R/C SYMMETRIC 导言|任意预算的有效像等于秩至多预算的轨迹，且为闭集。|F `StructureCompetition.RankOneAtom.range_effMap_eq_rankLocus`、`StructureCompetition.RankOneAtom.closure_range_effMap`|谱分解、秩次可加上界|已机验 / 标准三项 / 见有效模型盲审|
|08-E|R/C SYMMETRIC §1 定理 1|$2≤m≤n$，鲁棒开放恰为非零独立列方向，分量按有序符号词共 $2^m$ 个，不同闭像为 $B_0,…,B_m$ 且各必需。|`StructureCompetition.RankOneAtom.robust_iff_independent`、`StructureCompetition.RankOneAtom.component_classification`、`StructureCompetition.RankOneAtom.component_count`|消元、同步换列及补谱|已机验 / 标准三项 / 见有效模型盲审|
|08-L|同上|单槽有效映射相对其像为恒等且锥连通。$m>n$ 时鲁棒开放集连通，闭像为全空间。|`StructureCompetition.RankOneAtom.theorem1_one`、`StructureCompetition.RankOneAtom.theorem1_spare`|单槽满射及备用槽连通稠密|已机验 / 标准三项 / 见 P2 主结果盲审|
|08-M|R/C SYMMETRIC §1 最大开放限制|$2≤m≤n$，$M$ 恰为非零项列方向独立的元组，且可缩。|`StructureCompetition.RankOneAtom.stableCore_iff_active_independent`、`StructureCompetition.RankOneAtom.stableCore_contractible`|消元、有限谱原子补零、最大性|已机验 / 标准三项子集 / [独立审查](../StructureCompetition/Lean/Audit/P2_REFEREE.zh.md)和[盲审](../StructureCompetition/Lean/Audit/P2_BLIND_FINAL.zh.md)通过|
|08-W|R/C SYMMETRIC §2|$2≤m≤n$，有限 $t≥1$ 的 Schatten 单位球面上 $W_∞^t=1−m/n$，$W_1^t=1−⌊m/2⌋/n$。|F `StructureCompetition.schatten_W_inf_rpow`、`StructureCompetition.schatten_W_one_rpow`|08-E 将实际分量闭像与 `sigFamily` 等同，`StructureCompetition.RankOneAtom.component_schatten` 已接通|已机验 / 标准三项 / 见有效模型盲审|
|08-P|R/C MATRIX-POLYNOMIAL 导言、§2|任意 $n≥1$ 的实对称或复 Hermitian 矩阵，正首项奇次实多项式，τ 为严格极值切分的闭值域覆盖实线最少数。全空间的最小闭像覆盖数为 $C(n+τ−1,n)$。|F `StructureCompetition.MatrixPolynomial.exact_global_strategy_count`|排序谱、区间见证、分量词双射，重放覆盖上界和下界|已机验 / 标准三项子集 / 见 P3 盲审|
|09-B|R/C BINARY-CLASSIFICATION 导言|非零实二元齐次型 $d≥3$ 的圆周一致范数与 Bombieri 范数之比的局部极小，模正交变换和非零缩放，仅有 $Re(x+iy)^d$ 和偶次径向型，后者非全局。|`StructureCompetition.BinaryForms.ratio_classification`|接触、循环符号界、三次例外与支撑饱和|已机验 / 标准子集 / 四关通过|
|09-A|R/C ANGULAR 导言、§1|保持输入的平面 proper 满射，两坐标同正次数齐次，按稳定规则在任意范数单位球面出现固定误差为正的最低次数为六。|待建|绕数、角振幅与稳定集，六次构造及低次排除|未开始 / — / 待审|
|10-X|R/G THREE-SHARED §§1、5|取 §1 的 $W,G,T,H$。每个 $m≥6$，令 $X_m=W+span(GTH^{j−7}:7≤j≤m)$。则维数 $m+2$，每个目标可用至多 $m$ 门精确算出，共享及共享闭包成本均为 $m+1$。|`StructureCompetition.ThreeShared.nested`、`strict_error`|专用两乘积恒等式、前缀强制、极限平方交集与紧性、七次必要条件。共享闭包在单位球面一致逼近|已机验重放 / 标准三项子集 / [三审](../StructureCompetition/Lean/Audit/THREE_SHARED_REFEREE.zh.md)及[盲审](../StructureCompetition/Lean/Audit/THREE_SHARED_BLIND.zh.md)通过|

第六章新增候选 [06-JP56 至 06-TX56](RESEARCH_DELTA.zh.md) 另列，尚未验收。

第八章新增声明及上游依赖详见 [08-P2-00 至 08-P2-11 及后续分项](../StructureCompetition/Lean/Audit/STATUS_SYMMETRIC.md)。[有效模型盲审](../StructureCompetition/Lean/Audit/P2_BLIND_FINAL.zh.md) 仅对应报告内冻结快照。

[08-P3-B1 至 08-P3-B4](../StructureCompetition/Lean/Audit/STATUS_BLOCKS.zh.md) 记录原文 §5 分块组合，含最大度量下的闭球、球面阈值及独立标量通道。

[08-P3-A1 至 08-P3-A5](../StructureCompetition/Lean/Audit/MAXIMAL.zh.md) 依次对应极大区间、排序与坐标投影、分量分类、反链内最小覆盖、五次严格差距例。来源为 R/C MATRIX-POLYNOMIAL §§1–2，五次例为新增推论。精确声明见上表所链接分项文件，公理均属标准三项子集。

[08-P3-C1 至 08-P3-C4](../StructureCompetition/Lean/Audit/STATUS_COEFFICIENTS.zh.md) 记录所有充分小正 ε、导数根与临界值、共同见证、系数空间中统一的算子误差跃迁。[独立数学复核](../StructureCompetition/Lean/Audit/P3_COEFF_MAX_REFEREE.zh.md) 逐项给出 §§1–3 的量词边界与误读反例。

[第一章独立工程](Legacy4371/README.zh.md) 对照 01-M、01-30-Q、01-30、01-31-exact、01-D 和 01-ABC。[第三关独立数学审计](Audit/FOUNDATIONS_REFEREE.zh.md) 复算原件并通过上列输出层定理。01-ABC 的统一非零多项式消灭三图并以外的全部恰 32 次输出，但程序存在性谓词没有记录历史标签。若某个其他历史的输出也在三图中，不能仅由该覆盖式推出它也属于上述零集。逐历史像维数需要单独的带标签陈述。第四关待独立复现。每条本地具名证明的依赖及来源行号见 [逐声明表](Legacy4371/DECLARATIONS.tsv)。

[08-CU-01 至 08-CU-10](../StructureCompetition/Lean/Audit/CUBIC.zh.md) 记录三次族适当性、立方同胚、谱条件、严格取整、阈值、表示最小化与单切分距离。[08-P3-G](../StructureCompetition/Lean/Audit/GLOBAL.zh.md) 记录 R/C MATRIX-POLYNOMIAL §§1、5 的严格极值、全空间扩展实值曲线与两个实际表示最小值。两组均已联合机验且公理为标准三项子集，第三、四关及边界见下。

[08-FM-01 至 08-FM-09](../StructureCompetition/Lean/Audit/FINITE_MENUS.zh.md) 将 R/C CUBIC-MENUS §2 式 (2) 加两侧端点的有限判据接回原模型，覆盖最坏平坦谱、严格违反、所有表示最小化。另见 [08-FM-10 的零高度极限与预算分界](../StructureCompetition/Lean/Audit/LIMIT.zh.md) 和 [08-P3-CT 的临界容差穷尽性](../StructureCompetition/Lean/Audit/CRITICAL.zh.md)。已严格机验并重放，公理均为标准三项子集。[42 模块独立数学复核](../StructureCompetition/Lean/Audit/CUBIC_REFEREE.zh.md) 包括 1,968 组菜单和 1,856 次标量覆盖复算。[第四关复现](../StructureCompetition/Lean/Audit/CUBIC_BLIND.zh.md) 给出主结果范围，等价组合的单列推论与计算旁论分开追踪。

[08-ALG-1 至 08-ALG-7](../StructureCompetition/Lean/Audit/ALGORITHM.zh.md) 覆盖 R/C CUBIC-MENUS §2 最短菜单、二分及比较次数。[08-SP-1 至 08-SP-3](../StructureCompetition/Lean/Audit/SPACING.zh.md) 对应 R/C SPACING 14–30 行的 `StructureCompetition.Spacing.spacing`、第 51–57 行的充分判据 `StructureCompetition.Spacing.Assumptions.of_sequential` 和修正反例 `StructureCompetition.Spacing.Oscillation.threshold_not_sequential`。两组均已严格机验和重放，标准三项公理子集，两轮审查见下方网格记录。

[第一章第三批](Legacy4371/README.zh.md) 按原稿定位新增 01-32-E、01-32-C、01-32-7 及 05-A6，分别记录偶多项式、三次项尾部、七门上界与有理闭立方刻画、`MultiplicationBudget.AlgebraicBoundary.D_six` 等。另见 [一般和小预算](Legacy4371/Connections/README.zh.md) 中的 05-A、06-5、06-7/8 及 05-D 条件归约，及其[逐声明清单](Legacy4371/Connections/DECLARATIONS.tsv)。均已严格机验及重放，仅含标准三项子集。五、六门结果无条件，七八门的有限窗口归约保留具体待证次数。两项独立审查未继承至新增结果。

[08-AR-1 至 08-AR-5](../StructureCompetition/Lean/Audit/ARITHMETIC.zh.md) 为 CUBIC-MENUS §§2–3 精确实代数比较、二次方程和两个有理可执行指数。[08-FM-11](../StructureCompetition/Lean/Audit/BOTTLENECK.zh.md) 补单边最大值、实际路径、私有分量唯一性和表示最小化。08-TR-1 对应 CUBIC-TRANSITION §§1–2 连续费用与密度，包括 `StructureCompetition.CubicTransition.critical_thresholds`、`criticalL_isGreatest`、`critical_level_unique`、`fixedH_minimum` 和 `fixedH_joint`。三组已机验、重放，公理为标准三项子集。[第三关](../StructureCompetition/Lean/Audit/GRID_ARITHMETIC_REFEREE.zh.md) 逐项说明当时剩余连接。第四关见下方网格记录。

[08-TR-2 至 08-TR-7](../StructureCompetition/Lean/Audit/TRANSITION.zh.md) 覆盖 R/C CUBIC-TRANSITION 的有限误差、固定折叠高度矩阵值及分布、零误差区和积分常数。路径与任意非空切分菜单双向对应，见 `StructureCompetition.CubicTransition.cubic_optimum_eq`、`fixed_matrix_limit`。已严格机验与重放，公理为标准三项子集。[独立数学复审](../StructureCompetition/Lean/Audit/TRANSITION_REFEREE.zh.md) 和[固定高度盲审](../StructureCompetition/Lean/Audit/TRANSITION_FIXED_BLIND.zh.md) 已通过。

[01-31-Q、01-32-Q](Refinements/README.zh.md) 对照 R/degree30/manuscript.tex 第 234–240、314–323 行，用 `MultiplicationBudget.SharpCube` 的区间转实数引理，在 `MultiplicationBudget.Boundary31.Sharp` 和 `MultiplicationBudget.Cubic32.Cert.Sharp` 内各自证明 `sharp_cover` 及数值细项。12 个模块已机验与重放，[95 条具名证明](Refinements/DECLARATIONS.tsv) 只用标准公理子集。[第三关独立数学复核](Audit/REFINEMENTS_REFEREE.zh.md) 和[独立重放](Audit/REFINEMENTS_BLIND.zh.md) 已通过。[核心第三关补审](Audit/FOUNDATIONS_EXTENDED_REFEREE.zh.md) 针对 a5a198e1 的闭包、三套 33 维证书、雅可比、参数计数与输出层分类，未覆盖新带标签历史或新定量包。

[01-J-M](Minors/README.zh.md) 对应 R/M degree32/classification 表中三个具体整数。已由 `MultiplicationBudget.Rank32.Minors.manuscript_minor` 从 35 个原权重中选取原列，证明实系数雅可比子式的模 101 余数为 48、30、59。8 个模块、[122 条具名证明](Minors/DECLARATIONS.tsv)已严格机验与重放，标准公理子集。[第三关](Audit/MINORS_REFEREE.zh.md) 另从整数卷积和消元独立复算。[第四关](Audit/MINORS_BLIND.zh.md) 已重新构建、重放并与原稿核对。

[01-H](Histories/README.zh.md) 对应 R/M degree32/classification.md 的逐历史穷尽。`MultiplicationBudget.Histories.program_classification` 同时分类真实带标签程序的开像与闭包内点，`classification` 接到三图、整个排除并的 32 参数覆盖和单个非零多项式关系。严格增长 20 行及五个重复层次均由真实程序推出。重复 4 的参数上界由 29 收紧到 28，未声称是最小值。23 模块、[145 条具名证明](Histories/DECLARATIONS.tsv)已机验与重放，标准公理子集。[独立数学复审](Audit/HISTORIES_REFEREE.zh.md)与[第四关](Audit/HISTORIES_BLIND.zh.md) 已通过。

[01-16-J](EvenAnchor/README.zh.md) 对应 R/M degree30/manuscript.tex 第 169–221 行。由 `MultiplicationBudget.Even32.Manuscript.manuscript_det` 得原 16 阶系数行列式 $-2^{46}$，余数为 19。`value_program` 经独立系数到门权重的编译接上真实程序，`scaled_in_chart`、`five_products`、`six_products_even` 从此子式推出覆盖。8 模块和 [53 条具名证明](EvenAnchor/DECLARATIONS.tsv) 已核验重放。标准公理子集。[第三关](Audit/EVEN_ANCHOR_REFEREE.zh.md) 已独立复算，[第四关](Audit/EVEN_ANCHOR_BLIND.zh.md) 已通过。

[01-J34、01-RAY、01-Q、05-Q](Extensions/README.zh.md) 对应 34 权重图、过单项式的直线与有限系数查询。入口包括 `MultiplicationBudget.Chart.neighbourhood34`、`MultiplicationBudget.MonomialRays.tangentConeAt_monomial` 和 `MultiplicationBudget.UniversalQuery.rationalBox_iff`。任意预算与次数的不稠密性等价于存在有理开盒，不自动给出判定答案。8 模块和 [114 条具名证明](Extensions/DECLARATIONS.tsv) 已核验重放。标准公理子集。[第三关](Audit/EXTENSIONS_REFEREE.zh.md) 与[第四关](Audit/EXTENSIONS_BLIND.zh.md) 均通过。

[08-AR、08-FM-11、08-TR-1、08-ALG 与 08-SP 独立盲审](../StructureCompetition/Lean/Audit/GRID_ARITHMETIC_BLIND.zh.md) 已对 chapter8b 的 136 个相关模块独立重建、审计和重放。适用范围以冻结输入为准，SPACING 原稿错误逆向见 E-4。

[01-HI](HistoryIndex/README.zh.md) 延续 R/M degree32/classification.md 的模型，细化到[全部 89 条标签序列](HistoryIndex/HISTORIES.tsv)。命名空间 `MultiplicationBudget.Histories.Index`。由 01-H 的 `inspect`、翻倍上界与插入定理推出 `index_program_iff`、`feasible_card`、`five_and_six`。每行都有真实程序，`query_spec` 与 `query_obstruction` 说明费用为 33 的三个主导族及其余 86 条的共同代数障碍。费用是覆盖参数上界。10 模块、[63 个具名证明](HistoryIndex/DECLARATIONS.tsv) 已严格机验和重放，仅用标准公理子集。[第三关](Audit/HISTORY_INDEX_REFEREE.zh.md) 另验 912,294 个实际因子对。[第四关](Audit/HISTORY_INDEX_BLIND.zh.md) 用独立次数枚举核对全部 89 行并重建重放。

[08-TR-8 至 08-TR-14](../StructureCompetition/Lean/Audit/CRITICAL_TRANSITION.zh.md) 对应 R/C CUBIC-TRANSITION §§1–2，沿 08-TR-1 至 7、08-SP 的充分方向证明 `StructureCompetition.CubicTransition.critical_matrix_limit`，并对分量菜单由 `component_labels`、`fixed_component_limit` 与 `critical_component_limit` 证明去重、计重分布。计重结论要求该列菜单达到原映射的最优渐近常数。机验及重放通过，仅三标准公理子集。[第三关含修订](../StructureCompetition/Lean/Audit/TRANSITION_REFEREE.zh.md)、[临界盲审](../StructureCompetition/Lean/Audit/TRANSITION_CRITICAL_BLIND.zh.md) 及分量标签的独立盲审通过。

[08-P3-D、S、G、B5](../StructureCompetition/Lean/Audit/MATRIX_SUPPLEMENT.zh.md) 对应 R/C MATRIX-POLYNOMIAL 导言、§§1–6。正首项下的微分可逆性由 `StructureCompetition.MatrixPolynomial.regular_iff` 给出，`cube_open_singular` 分开逐点开与微分可逆。两种首项符号的计数和误差、取等时的逐支几何与系数稳定性、有限独立分块的逐点解析性和球面计数分别见 `OddRealPoly.exact_count`、`sharp_private_stability`、`signed_block_analytic`、`signed_block_curves`。18 模块核验和重放通过，标准公理子集。[数学复审](../StructureCompetition/Lean/Audit/MATRIX_FINAL_SUPPLEMENT_REFEREE.zh.md) 与[独立复验](../StructureCompetition/Lean/Audit/MATRIX_FINAL_SUPPLEMENT_BLIND.zh.md) 已通过，后一份包含 08-TR-14。

[01-TQ、01-TS、01-TM](TaylorProofs/README.zh.md) 细化 R/M degree32/taylor_exp/manuscript.tex 第 32–124 行。依赖 01-H 的原始标签、01-31-Q 的区间估计与 01-Q 的权重表示。由 `MultiplicationBudget.Taylor32.Paper.unique_real_solution` 与 `labelled_solution` 给出指定闭盒内的准确解及因子次数。形式幂级数的 `inverse_coefficient`、`forced_zero` 连接五门障碍。`MultiplicationBudget.MatrixProgram.matrix_taylor_exact` 对每个正阶的统一矩阵程序给出六门下界，同一套六门权重适用所有阶。9 个模块和实际引用的 13 个上游模块经严格编译和重放，本包 [90 条具名证明](TaylorProofs/DECLARATIONS.tsv) 仅用三标准公理的子集。[独立数学审查](Audit/TAYLOR_PROOFS_REFEREE.zh.md) 通过，第四关另排。

[03-OB-1 至 03-OB-4](OrderedB/README.zh.md) 由 S 下 inputs/five-d/verify.py 第 92–108 行、reflection-free-rows.md §§1–4 和 b-parity.md 首节直接建立原有序 33 参数图。完整命名空间 `MultiplicationBudget.OrderedB`。由 `raw_change`、`reduceFiber`、`generic_exclusion`、`missed_open_image` 给出两列的自由性、29 变量等价求解和旧限制漏掉的实开集。由原图正则点、Baire 定理和有限可分扩张的嵌入数得 `degree_finite`、`degree_positive`、`dSix_of_odd`。已机验和逐项重放，19 模块、1,038 个常量、[241 条具名证明](OrderedB/DECLARATIONS.tsv)，只用标准公理子集。[第三关](Audit/ORDERED_B_REFEREE.zh.md)与[第四关](Audit/ORDERED_B_BLIND.zh.md)已核。总偶性另计。

[01-J34-N](Chart34Exact/README.zh.md) 对照 R/M README.md 第 176 行的原权重与原列序。命名空间 `MultiplicationBudget.Chart.Exact34` 的 `manuscript`、`joint_neighborhood`、`local_coverage` 依赖 01-J34，核对系数、取样、Vandermonde 三个行列式模 101 分别为 53、66、87。任意指定原权重开邻域内可实现恰 32 次系数的一个开球。4 个上游和 10 个本包模块已机验、重放，共 711 个常量，其中本包 391 个，标准公理子集。[数学复核](Audit/CHART34_EXACT_REFEREE.zh.md) 与[独立重建](Audit/CHART34_EXACT_BLIND.zh.md) 均已通过。

[01-M 至 01-ABC 等基础结果的独立重建](Audit/FOUNDATIONS_BLIND.zh.md) 覆盖核心与连接包共 146 个模块，逐项核对 4,542 个常量。历史未接入的 A/B/C 结论、七八门未决输入不在此验收范围。

[01-CX](ComplexChart/README.zh.md) 取 R/M README.md 第 176 行与 degree32/classification.md 第 49 至 61 行的真实线路。命名空间 `MultiplicationBudget.ComplexChart`。由 01-J34、三图开像、Chevalley 和零点定理得到 `pointwise_constructible`、`common_principal`、`common_dense`。对每个 32 次复目标与任意正误差，`same_degree_with_fixed_slot` 给出一个四图同时能产生的同次六乘近似，原 34 权重的零基第 29 项固定为 5。实权问题保留。4 个上游与 7 个本包模块已机验重放，本包 124 项公理打印及 [39 条具名证明](ComplexChart/DECLARATIONS.tsv) 仅用标准公理子集。[第三关](Audit/COMPLEX_CHART_REFEREE.zh.md) 和[独立重建](Audit/COMPLEX_CHART_BLIND.zh.md) 均通过。

[08-AR-6 至 08-AR-9](../StructureCompetition/Lean/Audit/ARITHMETIC.zh.md) 对应 R/C CUBIC-MENUS §3 及 cubic_menu.py 的合并判零和整数包围。由平方类线性无关、清分、符号区间和精度加倍终止得到 `StructureCompetition.CubicArithmetic.DyadicTest.sign_correct`、`StructureCompetition.CubicArithmetic.same_solve` 与 `StructureCompetition.CubicArithmetic.dyadic_game`。无符号近似或精度上限假设。已机验重放和[独立数学审查](../StructureCompetition/Lean/Audit/DYADIC_REFEREE.zh.md)，公理限于标准三项，[独立盲审](../StructureCompetition/Lean/Audit/DYADIC_BLIND.zh.md)重建并重放 95 个模块。

[10-SR-1 至 10-SR-4](../StructureCompetition/Lean/Audit/SHARED_READOUT.zh.md) 来自 R/C SHARED-READOUT.md。命名空间 `StructureCompetition.SharedReadout`，本批到 `Envelope` 为止。有限维实内积空间、非空候选族和正预算下的 `width_lower` 给出球面带下界。余维二、`extendsThrough` 和单策略正误差下 `two_dimensional` 同时给出自适应零误差及两侧正弦界。分维闭包与菜单最优性见 `grass_iff_same_rank`、`optimal_list`、`width_zero_iff`。奇异值与密度见 `singular_formula`、`density_attained`、`envelope_tendsto`。11 份证明源与 [119 个显式目标](../StructureCompetition/Lean/Audit/AxiomsSharedReadout.lean) 均机验重放，仅用标准公理子集，积分极限、后续独立审查见 10-SR-5。

[03-BP-S](ABC/ReviewB/README.zh.md) 复核 S/A b-parity.md 第 5–11 行。原 33 参数有序图的泛型复次数 $N$ 为偶数，证据层级为修订后的计算机辅助论证。原门与十一行双向回代、双反射、[335 组复算](ABC/ReviewB/TRANSFER.zh.md)、八次与其余无穷分区及双方向的奇次障碍见全文。两模式共用 msolve。Lean 的 `MF25.ReflectionParityAssembly.assemble` 尚需真实赋值质量分解与各支偶性，未验收为端到端定理。该结果不包括旧十次铅笔 $H_{old}$ 的另行分类或 $d(6)$ 的值。

[10-SR-5 至 10-SR-8](../StructureCompetition/Lean/Audit/SHARED_READOUT_LIMIT.zh.md) 对应 R/C SHARED-READOUT.md 式 (2) 及 §3 的一般范数转移。命名空间 `StructureCompetition.SharedReadout`。共用子空间加二维商、全方向可达及单策略正误差下，`universal_limit` 给出 $k w_k$ 趋向密度积分的一半，`actual_optimal_exists`、`actual_distribution` 和 `universal_distribution` 给出原读出族的渐近最优序列，以及原族和分维闭包下最近角的弱收敛。无需密度几乎处处连续。[201 个公开目标](../StructureCompetition/Lean/Audit/AxiomsSharedReadout.lean) 机验重放，标准公理子集，[数学审查通过](../StructureCompetition/Lean/Audit/SHARED_READOUT_REFEREE.zh.md)。具体四十四次、跨预算例和盲审另列。

[09-BM-1 至 09-BM-4](../StructureCompetition/Lean/Audit/BINARY_MODE.zh.md) 来自 R/C BINARY-MODE.md 导言与 §1。命名空间 `StructureCompetition.BinaryMode`。实输入维数为 2、n，输出维数 m。全局下界和实现见 `lower_bound`、`ratio_attained`。在 $m≥n≥2$ 时 `nearest_family` 给出连续统多个最近点。在 $n>0$ 时 `feasible_iff_completion` 给出补行刻画。首批 `large_local_iff_global` 要求 $m≥2n$。21 个模块和 [127 项公开目标](../StructureCompetition/Lean/Audit/AxiomsBinaryMode.lean) 已机验重放，标准公理子集，[第三关复审](../StructureCompetition/Lean/Audit/BINARY_MODE_REFEREE.zh.md)通过。其余局部范围、定量部分、独立盲审分批记录。

[01-RD](RealDegrees/README.zh.md) · 研究提交 `53f90cfff7cc298c0101556d4853dc8b110cabbc`，G REAL-SPECTRA-67.md §§1–3。对 $r=15,16,17$ 和 $r=21,\ldots,28$，任意恰 r 次实系数多项式分别有五门、六门精确程序。命名空间 `MultiplicationBudget.RealDegrees` 的 `D15.universal` 至 `D17.universal` 及 `D21.universal` 至 `D28.universal`。依赖无截断卷积、程序语义、`Chart.system_cover`、`Certificate.near`、`Certificate.exact_all` 和核心的 `exact_coverage_of_local_monomial`。16 模块、855 个本地常量、[79 条具名证明](RealDegrees/DECLARATIONS.tsv) 均机验重放，仅用标准三公理子集。[数学审计与独立回代](Audit/REAL_DEGREES_REFEREE.zh.md)和[第四关独立重建](Audit/REAL_DEGREES_BLIND.zh.md)通过。原稿其余七门行未列入本项。

[05-SEG、05-QB](BudgetAsymptotics/README.zh.md) · R/G SEGMENT-TRANSFER 与 TRANSFER-FRONT 的整数取整、相位表及真实门连接。命名空间 `MultiplicationBudget.BudgetAsymptotics`。由 `Segment.two_term` 和 `Segment.degree_liminf_strong` 得到**整数长度**的二项展开和归一化三阶下极限不小于 0.613。另由 `Circuit.quadratic_through`、`Circuit.quadratic_lower` 在所有自然数 m 上精确覆盖次数至多 $\lfloor(m+2)^2/4\rfloor$ 的每个实多项式。本包的 `Segment.bound_from_wiring` 明确保留 `Wired m` 前提，05-R 尚不能由长度计算单独得到。重建 1 个上游和 28 个本包模块，454 个常量、[143 条具名证明](BudgetAsymptotics/DECLARATIONS.tsv)，公理限于标准三项，独立审查另列。

[09-BM-5 至 09-BM-7](../StructureCompetition/Lean/Audit/BINARY_MODE.zh.md) · R/C BINARY-MODE.md 全局值、局部分类、奇方轨道及 §5 下降。前缀 `StructureCompetition.BinaryMode`。对 $m≥n≥2$ 的非零全张量，`binary_mode` 给出局部到全局、全部方向接触及连续统最近点，`odd_orbit_iff` 辨认奇方例外。对 $m≥n>0$ 的非零非全局输入，`cubic_descent` 给出同一 Frobenius 球面上所有足够小半径内的三次下降。前 51 模块及 283 个公开目标机验、重放、标准公理通过，补审在后批。

[10-PS-1 至 10-PS-3](../StructureCompetition/Lean/Audit/PENCIL_SELECTION.zh.md) · R/G PENCIL-SELECTION 导言与 §4，`StructureCompetition.PencilSelection` 的 `individually_six`、`through_all`、`six_zero_iff` 给出非退化前缀下个体求值及 Grassmann 判据。15 模块含逐系数收敛接口、166 个显式目标，内核、公理、重放通过。一般铅笔的障碍不作为无条件前提。

[10-X-1 至 10-X-3](../StructureCompetition/Lean/Audit/THREE_SHARED.zh.md) · R/G THREE-SHARED §§1、5。对所有 $m≥6$，`StructureCompetition.ThreeShared.dim_targets`、`individual`、`joint` 在原始多项式模型证明维数 $m+2$、每个目标有 m 门程序且存在一套 $m+1$ 门公共程序。4 源、55 项公开目标已编译、核对标准公理并重放。下界及两次独立复审另列。

[01-SPEC](Spectra/README.zh.md) · R/M README 第 168–172 行和 53f90cfff7cc298c0101556d4853dc8b110cabbc 的 G REAL-SPECTRA-67 §1。命名空间 `MultiplicationBudget.Spectra`。任意域上对 0 至 6 门，`possible_iff` 将可能次数归约到六门允许表并给出显式单项式程序。实系数下 `through_twenty_eight`、`six_pointwise`、`open_iff`、`identity_free_iff`、`dense_iff`、`universal_iff` 和 `dense_minima` 联立六门逐次数谱、开像、稠密与 29、30、31 的最小稠密预算。32 次保留实稠密及逐点全覆盖两个判定。依赖 01-RD、GeneralChain、四倍次数构造及核心 01-30、01-31、01-J、01-D。11 个 Connections 和 15 个 RealDegrees 模块全部重建重放，再核 7 个本包模块的 90 个常量与 [47 条具名证明](Spectra/DECLARATIONS.tsv)。标准公理子集，[第三关](Audit/SPECTRA_REFEREE.zh.md)、[第四关](Audit/SPECTRA_BLIND.zh.md)均通过。

[09-BM-8](../StructureCompetition/Lean/Audit/BINARY_MODE.zh.md) · R/C BINARY-MODE §5。对两个正交对角项之和，`StructureCompetition.BinaryMode.exact_cubic_order` 在同一邻域给出三阶下降的存在下界和全张量三阶上界，`cube_witness` 核对原稿显式路径。58 个模块、317 个公开目标通过内核、标准公理和重放。

[10-PS-4 至 10-PS-6](../StructureCompetition/Lean/Audit/PENCIL_OBSTRUCTION.zh.md) · R/G THREE-SHARED §2 的实乘积排除。前缀 `StructureCompetition.PencilSelection`。由移动行表与七次式排除第二实方向，`sixth_impossible` 容许两个因子都使用第五门，容许系数发散。34 个模块、318 个公开目标通过内核、标准公理和重放。独立复核见 10-X 的相应子链。

[10-X-4 至 10-X-7](../StructureCompetition/Lean/Audit/THREE_SHARED.zh.md) · R/G THREE-SHARED §§1–3、5。前缀 `StructureCompetition.ThreeShared`。`fifth_intersection`、`no_flag`、`shared_costs` 给出全部嵌套例下界。`finite_flag` 证明 W、K、J 的共享和共享闭包成本分别为 7、8、9。`strict_error` 对每个正整数 j、每个足够大的完整系数空间以及其上任意实范数给出严格正的统一分离常数，所有目标均可自适应精确计算的结论针对嵌套族。总入口 `nested` 仅要求 $m≥6$。20 个模块、172 个公开目标通过内核、标准公理和重放，四关已过。其余个体内部性和 §4 扰动另列。

05-SEG、05-QB 的[第三关](Audit/BUDGET_ASYMPTOTICS_REFEREE.zh.md)及[第四关](Audit/BUDGET_ASYMPTOTICS_BLIND.zh.md)已通过，05-R 的布线前提仍保留。

[01-G、01-F、01-B2](Generic32/README.zh.md) · R/M README 第 25–83 行、R/MatrixFormal 的 23 份原始 Lean。命名空间 `MultiplicationBudget`。在 01-ABC 的三个真实图上，`GenericExact.common_open_decides` 给同一个非空主开集上的判定等价，`FivefoldSlice.dSix_eq_32_iff_principal_slice` 与 `dSix_eq_30_iff_relative_fivefold_hole` 处理 28 参数切片。`FivefoldWitness.no_square16_certificate` 排除特定中心及半径的 SOS 证书。`Degree32BGeneric.generic_exact_B` 和 `TwoRationalBranches.two_actual_wires` 给中心化 B 的正则判据与整片邻域内两套不同实程序。A、C 的 `SwapParity.generic_even` 与 B 的奇偶性分开。另见[独立审查](Audit/GENERIC32_REFEREE.zh.md)。24 模块、1,929 个常量、[524 条具名证明](Generic32/DECLARATIONS.tsv)通过内核、标准三公理与导入重放。

[05-T、05-D 正向与首项](TaperedConstruction/README.zh.md) · R/G GENERAL-TAPERED、SECOND-TERM 式 (1)。命名空间 `MultiplicationBudget.TaperedConstruction`。真实 1、X 初始程序经分层微分、重叠行消元、校正和取整推出 `capped_through` 和 `expanded_deficit`。各充分大的 m，令 $T=\log_2m,V=\log_2T$，则 $0<m^2-d(m)≤m^2/(T+V)+48m^2/T^2$。实同次与代数边界均与 $m^2$ 渐近等价。`forward` 和三项 `iff_reverse` 把缺项归结为原始反向。35 个上游与 44 个本包模块通过空目录核验重放，[257 条具名证明](TaperedConstruction/DECLARATIONS.tsv)，本包 887 个常量均限于标准三公理。

[01-G、01-F、01-B2 独立复现](Audit/GENERIC32_BLIND.zh.md) 已过，24 份源、1,929 个本地常量和 524 条具名证明均独立核验。[复算脚本](Audit/recompute_generic32.py) 按照原始资料重算系数行列式、取样余数和五重根球证人。

[01-W5、01-W24、03-XF](Wires32/README.zh.md) · R/MatrixFormal 的 Degree32FiveCoefficients、Product24Twins 及 Product24TwinNeighborhood 等八份关联源、MultiplicationFieldExchange。命名空间 `MultiplicationBudget`。`Degree32FiveCoefficients.product20_five_coefficients` 和 `product20_discriminant` 给实际首一中心化 B 六门五行满射及收缩平方判据的适用边界。`Product24Twins.both_types_neighborhood` 给共同 33 维实邻域，其中共轭一侧保留非实性。`FieldExchange.field_exchange` 给两生成元关系在有限塔中的特征多项式与交换次数，保留不可约性及域塔相容条件，未将抽象结果数值化为 B 的奇偶性。11 模块和 868 个常量及 [191 条具名证明](Wires32/DECLARATIONS.tsv) 已验，仅标准三公理子集。[第三关](Audit/WIRES32_REFEREE.zh.md)及[独立复现](Audit/WIRES32_BLIND.zh.md)通过。

[08-P2 增补](../StructureCompetition/Lean/Audit/STATUS_SYMMETRIC.md) · 4 个有效模型推论和 5 个原始方阵实解析声明通过独立复验。共享读出 [10-SR](../StructureCompetition/Lean/Audit/SHARED_READOUT_BLIND.zh.md) 的独立重建包括 25 个业务模块、4 个上游及 2 个入口，585 个常量逐项核验。

[09-BM-9、10](../StructureCompetition/Lean/Audit/BINARY_MODE.zh.md) · R/C BINARY-MODE §6。`StructureCompetition.BinaryMode.stability` 和 `stability_nine` 对 $m≥n>0$ 且谱范数为一的实张量，证明到归一化全局极小者的平方距离至多为普通情形 $5η$、奇方阵 $9η$。保留原 $24η$ 版本。`sharp_stability` 给每个 $0≤η≤1$ 的 $3×2×2$ 例子，任何此类极小者都距离平方至少 $η/2$。累计 82 份、433 条公开目标通过内核、标准公理和重放。[独立复现](../StructureCompetition/Lean/Audit/BINARY_MODE_BLIND.zh.md)通过，初批之外的数学补审另列。

[09-BF-1](../StructureCompetition/Lean/Audit/BINARY_FORMS.zh.md) · R/C BINARY-FORMS 和 BINARY-CLASSIFICATION，`StructureCompetition.BinaryForms`。实齐次二元型的 Bombieri 几何、垂直点、最近纯幂、谱球局部极值等价和线性型的两条严格比较见 `projection_nearest`、`normalize_iff`、`independent_gap`、`nonreal_gap`。10 个模块、95 条公开目标机验、重放、标准公理通过。分类另列。

[10-PS-7](../StructureCompetition/Lean/Audit/PENCIL_DIRECTIONS.zh.md) · R/G PENCIL-SELECTION §§1–2 与两篇修复稿。`StructureCompetition.PencilSelection.preserving_the_pencil` 在同一图满足 $h≠0$、两个不同实根检验和无穷守卫时，对所有实射影方向及任何分离下界给出真实乘积修复。累计 50 个模块、429 条公开目标机验、重放、标准公理通过。具体目标的守卫证据另计。

[10-MC-1、2](../StructureCompetition/Lean/Audit/MOMENT_COMPARISON.zh.md) · R/C MOMENT-COMPARISON §1 的极值与 §2 的迹配对、核范数。`StructureCompetition.MomentComparison.Cone.dual_max`、`dual_max_unit` 和 `dual_equality` 针对闭、实数伸缩不变且张成的读出集合。`nuclear_max` 给出迹对偶。8 个模块、94 条具名证明通过内核、标准公理与重放，独立数学审查及盲审均通过。

[09-BF-2 至 5](../StructureCompetition/Lean/Audit/BINARY_FORMS.zh.md) · R/C BINARY-FORMS §§1–4、BINARY-BALANCE (1)、§§2、5 和 BINARY-CLASSIFICATION §§1、5。命名空间 `StructureCompetition.BinaryForms`。度数 $d≥3$，`binary_forms` 对谱球上的非恒定局部极大给出恰 d 个不同实射影临界方向、非退化性及接触数双界。径向型严格局部非全局。`LocalMaximum.balanced`、`Support.unique` 与单、双轴排除给小支撑结论，唯一性限制在非常定情形。50 模块、329 条公开目标机验重放，三标准公理子集。完整分类另列。

[10-PS-8、9](../StructureCompetition/Lean/Audit/PENCIL_ESCAPE.zh.md) · R/G PENCIL-SELECTION §§2–3、TWO-MARK-PROJECTION §§5–6 与 PARALLEL-REPAIR §§3–4。`StructureCompetition.PencilSelection` 的 `independent_rays` 保留比值不等条件，`GoodInfinity.escape` 只量化到所构造的整条平行端。61 份源、483 条公开目标机验重放，标准公理通过。

[10-MC-3 至 8](../StructureCompetition/Lean/Audit/MOMENT_COMPARISON.zh.md) · R/C MOMENT-COMPARISON §§1–4、§5 式 (7) 和 (8)。命名空间 `StructureCompetition.MomentComparison`。`comparison`、`power_transfer`、`transport_equality` 和 `reverse_distance` 分别处理闭包比较、近似成本、等号与反向阈值。`Cone.sampling_minimum` 对 Borel 概率测度给最小值，`Cone.Physical.sampling_infimum` 在稠密且全实数伸缩不变的实际输出集给下确界。`Cone.distance_maxima` 的核范数恒等式保留误差平方至多一半。29 份源、233 条公开目标机验重放，标准公理及[独立盲审](../StructureCompetition/Lean/Audit/MOMENT_COMPARISON_BLIND.zh.md)通过，第一批之后的第三关另列。

[01-OR-T、01-OR-R](Original32/README.zh.md) 对照 R 的 MatrixFormal.lean 第 4–33 行及 L 的 Product24TwinNeighborhood、Degree32FiveCoefficients。`MultiplicationBudget.Original32.actual_twins` 在 33 维共同邻域连接恰为 32 次的实分裂六门程序与同一多项式的复共轭有序表示。`actualB_image`、`contracted_miss_realizable`、`test_rows_iff` 证明 B 的第 23、24、15、16、7 行满射及收缩族缺口的投影可实现性。依赖 01-W5、01-W24、01-J 的电路和次数界。[10 条具名证明](Original32/DECLARATIONS.tsv)及全部 47 项公理核查、[第三关](Audit/ORIGINAL32_REFEREE.zh.md)、[第四关](Audit/ORIGINAL32_BLIND.zh.md)均通过。未从局部表示推断全局次数。

[05-E、05-CAP、05-TAIL](ReverseBounds/README.zh.md) 对应 R/G ROBUST-GROWTH §1、ENERGY §§1–5、ENDPOINT-LOSS §1 及 SECOND-TERM 的上限版本。前缀 `MultiplicationBudget.ReverseBounds`。`point_of_no_relation` 从实程序族给出代数独立域点。`capped_interval`、`capped_two_term`、`seven_halves` 给实际乘积次数上限为目标上限时精确覆盖、实稠密、无有理恒等式三种最大值的二项式及分母余项上极限 7/2。`capped_obstruction` 对固定二次上限给非零有理恒等式。`necessary_tail` 在无上限时仅给高次枢轴数的必要下界。依赖 05-T 与全体有效门的枢轴能量估计。[183 条具名证明](ReverseBounds/DECLARATIONS.tsv)、全部常量公理及重放、[第三关](Audit/REVERSE_BOUNDS_REFEREE.zh.md)、[第四关](Audit/REVERSE_BOUNDS_BLIND.zh.md)通过。未得到 5/3 上界或无上限 05-D 的反向二项式。

[09-BF-6、7](../StructureCompetition/Lean/Audit/BINARY_FORMS.zh.md) 从 R/C BINARY-CLASSIFICATION §§3–4 的交替、实根计数和支撑饱和得到分类。命名空间 `StructureCompetition.BinaryForms`。对 $d≥3$ 的非零实二元型，`ratio_classification` 分类一致范数与 Bombieri 范数之比的局部极小，`local_nonglobal_iff` 给偶次径向例外，`sharp_ratio` 给平方比下界 $1/2^{d-1}$ 和谐波等号。覆盖 81 份源、481 条目标，公理与重放通过，[独立数学审查](../StructureCompetition/Lean/Audit/BINARY_FORMS_REFEREE.zh.md)通过。更一般的驻点、数组形式及商空间计数另列。

[07-QE](../StructureCompetition/Lean/Audit/REAL_PROJECTION.zh.md) 对应 R/C INTRINSIC §2、MOMENT-COMPARISON §6。命名空间 `StructureCompetition.RealProjection`。由有限符号测试得到 `project`、`Semi.exists_vector`、`Semi.forall_vector`，允许任意有限维实向量量词。17 源、126 目标严格重放。[第三关](../StructureCompetition/Lean/Audit/REAL_PROJECTION_REFEREE.zh.md)及[第四关](../StructureCompetition/Lean/Audit/REAL_PROJECTION_BLIND.zh.md)覆盖 Quantifiers 及其依赖 16 源。Coordinates 的坐标等价和符号表另计。

[10-PS-4](../StructureCompetition/Lean/Audit/PENCIL_ANALYTIC.zh.md) 对照 R/G PENCIL-SELECTION §3。在 `Realizes`、非零前缀参数、两不同好根和无穷远条件下，`StructureCompetition.PencilSelection.two_rules` 和 `TwoRules.arcs` 给覆盖全体实射影方向的两条统一有界解析规则。再设 F 和 G 首一且次数为 24 与 20、精确标记至多一个时， `exactly_two_rules` 给最小数。90 源、609 条具名证明机验和重放，独立审查另列。

[10-M-5、6a](../StructureCompetition/Lean/Audit/MOMENT_COMPARISON.zh.md) 对应 R/C MOMENT-COMPARISON (9)–(13)。`StructureCompetition.MomentComparison.Cone.optimal_iff`、`Cone.all_covariances` 和 `Cone.inactive_mass` 处理最坏单位方向的最优分解、正误差平衡协方差与端点质量控制。由 (11)、(12) 得加权缺陷估计及每个精度的统一费用。幂次结论在本批中保留 `Envelope`。累计 40 源、287 项公理打印及重放，[第三关](../StructureCompetition/Lean/Audit/MOMENT_EXTENSION_REFEREE.zh.md)通过，第四关至 Distance。

[05-K14](KhanBounds/README.zh.md) 对应 R/G KHAN-SIEVE §§1–2。对 $m≥14$、$r≥m(m-1)$，`MultiplicationBudget.KhanBounds.rational_obstruction`、`closed_identity`、`nowhere_dense` 和 `some_separation` 给实际实输出与同次闭包上的非零有理恒等式、空内部和正距离分离。依赖 05-E、归一化、两向强制坐标与末门取余。17 模块公理检查和重放、[第三关](Audit/KHAN_BOUNDS_REFEREE.zh.md)、[第四关](Audit/KHAN_BOUNDS_BLIND.zh.md)通过。第三门表 (4,3,2) 的费用下界保留 5，原稿额外换基给 6。较弱下界已满足增长归纳。原表逐项同一性和 10–13 门另列。

[05-CUT](CutRanks/README.zh.md) 对应 R/G PIVOT-GAPS、MULTICUT、ROBUST-GROWTH §2 和 ENERGY。`MultiplicationBudget.CutRanks.obstruction` 对任意 $c<√(8/27)$ 和充分大的 $m$，在 $r≥m²−cm√m$ 时给无上限实输出上的有理障碍。`real_liminf`、`algebraic_liminf` 给实和代数亏损除以 $m√m$ 的下极限至少 $√(8/27)$。`pivot_gaps_liminf`、`multicut_liminf` 给两篇前稿的数值推论。21 模块、91 项具名证明及全部常量公理通过严格检查与重放，独立两关另计。

[09-BF-8 至 11](../StructureCompetition/Lean/Audit/BINARY_FORMS.zh.md) 对应 R/C BINARY-BALANCE 与 BINARY-CLASSIFICATION。命名空间 `StructureCompetition.BinaryForms`，$d≥3$。`critical_orbits` 在正交与缩放商计数，偶次 $d+1$，奇次 $(d+3)/2$。`Symmetric.classification`、`WorstGlobal.nearest`、`WorstLocal.nonglobal` 在完整对称数组的 Frobenius 单位球面处理真实最近点。`quadratic_iff`、`exact_cubic`、`fixed_energy_iff` 保留同次全扰动及双轴三次例外。138 源、775 项具名证明机验重放，[首批盲审](../StructureCompetition/Lean/Audit/BINARY_FORMS_BLIND.zh.md)、[增量第三关](../StructureCompetition/Lean/Audit/BINARY_FORMS_INCREMENT_REFEREE.zh.md)与[至 120 源的第四关](../StructureCompetition/Lean/Audit/BINARY_FORMS_INCREMENT_BLIND.zh.md)通过。

[07-QE-P、10-M-6b](../StructureCompetition/Lean/Audit/MOMENT_COMPARISON.zh.md) 对照 R/C MOMENT-COMPARISON §6。由 `StructureCompetition.RealProjection.Semi.power_bound` 加上有界表示项数和矩阵范数的半代数测试，`StructureCompetition.MomentComparison.Generates.envelope` 从 (12) 得统一费用幂界。`semialgebraic_comparison` 由 (11)–(12) 推 (13)，常数先于两锥。`semialgebraic_exact` 接零缺陷情形的无成本上限闭包。`DefectExample.small_unweighted` 和 `weighted_lower` 给出不按权计费的反例。实投影累计 21 份、138 条目标，二阶矩累计 52 份、341 条目标。[自动幂界复核](../StructureCompetition/Lean/Audit/MOMENT_AUTOMATIC_REFEREE.zh.md)、[实投影复现](../StructureCompetition/Lean/Audit/REAL_PROJECTION_GROWTH_BLIND.zh.md)与[二阶矩复现](../StructureCompetition/Lean/Audit/MOMENT_EXTENSION_BLIND.zh.md)均通过。

[10-PAIR](../StructureCompetition/Lean/Audit/PENCIL_GUARDS.zh.md) 对应 R/G PAIR-OBSTRUCTION §§1–4 及 §5 有理解例。`StructureCompetition.PencilSelection.pair_obstruction` 在弱标准对四项检验和整空间闭包障碍下给模 V 独立两向量的严格正距离。`pair_dichotomy` 另要求 $h≠0$。`shared_pair_dichotomy` 和 `genuine_feasible` 分别核对分离实例及可行实例。累计 150 源、929 项显式检查与重放，独立复核另计。

[07-S](../StructureCompetition/Lean/Audit/SEMI_GEOMETRY.zh.md) 对应 R/C INTRINSIC §2 的纤维基础。任意半代数子集按最后一个实坐标作有限覆盖，`StructureCompetition.SemiGeometry.strips` 使每个截面序凸、投影对其像开放。依赖 07-QE 的有限导数闭包与中值定理，首批 6 源、23 项目标机验重放。

[07-C、07-G、07-M](../StructureCompetition/Lean/Audit/SEMI_GEOMETRY.zh.md) · R/C INTRINSIC §2、STABLE-CORE §1。命名空间 `StructureCompetition.SemiGeometry`。对原模型的连续半代数图给出 `dense_robust`、`semi_robust`、`first_drop`、`later_drop`、`stabilization`。对所有连续半代数满射，`presentation_adaptive` 固定自适应极限，`simultaneous_minimum` 以同一实现对每个紧测试集和正整数 j 取得两种最小值，`strict_iff` 刻画严格优势。43 份业务源、171 条公开目标均通过。[分量复核](../StructureCompetition/Lean/Audit/SEMI_GEOMETRY_REFEREE.zh.md)和[分量复现](../StructureCompetition/Lean/Audit/SEMI_GEOMETRY_BLIND.zh.md)、[稳定核复核](../StructureCompetition/Lean/Audit/SEMI_STABLE_REFEREE.zh.md)和[稳定核复现](../StructureCompetition/Lean/Audit/SEMI_GEOMETRY_MINIMA_BLIND.zh.md)通过。PROPER-CORE 的无条件适当提升与同伦性质另列。

[09-BF-12、13](../StructureCompetition/Lean/Audit/BINARY_FORMS.zh.md) 对应 R/C BINARY-CODIM-ONE §§1–2。前缀 `StructureCompetition.BinaryForms`。`one_inactive_iff` 在没有局部极值前提下刻画一条不活跃临界线的正规形，`saturated_harmonic` 处理全接触。`FourierData.energy_formula` 和 `integrated_real` 保留实频率权的常数项。累计 173 源、904 条公开目标通过。[独立重建](../StructureCompetition/Lean/Audit/BINARY_FORMS_RATES_BLIND.zh.md)覆盖至 CodimensionOne 151 源，后续未计入该次重建。

[10-PAIR-8、10](../StructureCompetition/Lean/Audit/PENCIL_PENALTY.zh.md) 对应 R/G PAIR-OBSTRUCTION §§5–6。`StructureCompetition.PencilSelection.marked_comparison`、`penalty_identity`、`restricted_penalty` 由两项实际读出的系数恢复带半代数因子的比较和双标记闭包距离公式，保留缩放、平移和旧读出。190 源、1,176 条公开目标通过。全七门反向转移另属式 (9)。

[05-CUT 独立数学审查](Audit/CUT_RANKS_REFEREE.zh.md) 和[独立重建](Audit/CUT_RANKS_BLIND.zh.md) 通过，外部 Lean 核查含实际前缀和后缀的变分上界。原稿各分项的证明路线见包说明。

[05-Energy、05-Growth](Variations/README.zh.md) 对应 R/G ENERGY §§1–3 和 ROBUST-GROWTH §§1–5。命名空间 `MultiplicationBudget.Variations`。由真实的无有理恒等式假设，`estimate` 给同一条程序、域点和费用，允许任意门子集且只对入选门施加局部主元上界。对每个 $d≤a≤D$，令 $T=\log_2 m$、$s=2+18/\log_2(3/2)$，则
$$
\frac{1}{16s}\le\liminf\frac{(m^2-a(m))T}{m^2}
\le\limsup\frac{(m^2-a(m))T}{m^2}\le 1.
$$
`obstruction` 在每个固定 $c<1/(16s)$、充分大 $m$ 和所有 $r≥m^2-cm^2/T$ 给恰 $r$ 次实输出的非零有理障碍。允许中间超次抵消。`order` 及 `deficit_theta` 证明缺口量级，不给 $D-d$ 的同阶下界。[独立数学审查](Audit/VARIATIONS_REFEREE.zh.md)及[盲审重建](Audit/VARIATIONS_BLIND.zh.md)通过。

[05-HALF](ShiftProfiles/README.zh.md) 对照 R/G ADAPTIVE-HALF，命名空间 `MultiplicationBudget.ShiftProfiles`。对任意固定实数 $c<1/2$，存在仅依赖 $c$ 的起点，在其后所有 $m$ 及每个 $r≥m^2-cm^2/\log_2m$，`obstruction` 给出消去该次数全部至多 $m$ 门实输出的非零有理多项式。允许超次抵消。对每个 $d≤a≤D$，`bounds` 给出 $(m^2-a(m))\log_2(m)/m^2$ 的下极限至少 $1/2$，上极限至多 $1$。两条直接推论为 `adaptive_half` 与 `algebraic_half`。已通过[独立数学审查](Audit/SHIFT_PROFILES_REFEREE.zh.md)和[盲审重放](Audit/SHIFT_PROFILES_BLIND.zh.md)。

[10-TR](../StructureCompetition/Lean/Audit/TRANSLATED_MATRICES.zh.md) 对照 R/C TRANSLATED-MATRICES 全文。矩阵平移对应实际多项式平移。对实对称矩阵族及总秩 $k$，平移下界指数 $\kappa>0$ 时零和迫使各项为零，$\kappa>2k$ 时补块为零且各项秩至多 $2k$，$\kappa>4k-2$ 时各项半正定且共用支撑。给出严格秩一阈值的反例和有限正测度的几乎处处版本。`positive_refined` 允许单矩阵用最低主元修正。四关通过。

[10-IG1](../StructureCompetition/Lean/Audit/ISOLATED_GAPS.zh.md) 对照 R/C ISOLATED-GAPS §§1、5。真实旧寄存器、自由系数、平行乘法、任意三行和两个特殊前缀均已机验。此处只登记式 (1)–(3) 及 §5 的任意头部构造。

[10-PS7](../StructureCompetition/Lean/Audit/PENCIL_SPHERE.zh.md) 与 [10-PS8](../StructureCompetition/Lean/Audit/PENCIL_FLAG.zh.md) 对照 R/G SEVEN-FLAG §1、PAIR-OBSTRUCTION §6 式 (9)。七次乘积的代数独立 45 维输出有唯一通过筛选的主导历史。真实同次输出与通过检验的主图几乎处处有同一成员资格，两者闭包在球面上也几乎处处一致。在保留通过检验的实际标记对的限制下，$E_7≤\operatorname{ess\,sup}D_R$，两侧同时为零。结论不判定零性。[早期盲审](../StructureCompetition/Lean/Audit/PENCIL_SELECTION_BLIND.zh.md) 对应最初 150 份源。

[09-C14、09-C15](../StructureCompetition/Lean/Audit/BINARY_FORMS.zh.md) 对照 R/C BINARY-CODIM-ONE §§3–4。核对低次能量导数与邻域增益，合并单条非活动线排除。实临界线恰 $d$ 条时，通过整弧长度、三角乘积及交错得平衡非谐波型的 $(1-2(l/\sqrt d)^2)\log d≤16$ 和相应下极限 $1/\sqrt 2$。不调用局部极大全分类。

[05-SP](Specialization/README.zh.md) 对照 R/G PROB-PACK §1。`MultiplicationBudget.Specialization.necessary` 在原模型上从无有理恒等式出发，给同一程序、独立系数点、全体子集估计和可延伸的枢轴状态。对每个可达 $D$ 先选非空 $F⊆D$，再对每个 $x∈F$ 选非空 $G_x⊆D$，两次丢弃的数量之和不超过本门费用。每个允许的 $y$ 都能把状态延伸到包含 $D$ 和 $x+y$ 的下一状态。切口反向乘子包含直接读出，前缀费用可保留。四关通过。

[09-C16](../StructureCompetition/Lean/Audit/BINARY_FORMS.zh.md) 对照 R/C BINARY-CODIM-ONE §5。单位圆开弧单值延拓与有限采样 Poisson 估计给外部逆函数上界。保留平衡、非谐波和恰 $d$ 条临界射影线等相应条件，得 $\liminf l/\sqrt{d\log d}≥1/\pi$。此为条件下界，未推出相应极大元序列存在。独立[数学审查](../StructureCompetition/Lean/Audit/BINARY_CODIM_ONE_REFEREE.zh.md)及[盲审](../StructureCompetition/Lean/Audit/BINARY_FORMS_LOSS_BLIND.zh.md)通过。

[09-A17、09-E18](../StructureCompetition/Lean/Audit/BINARY_FORMS.zh.md) 对照 R/C BINARY-ASYMPTOTIC §1、BINARY-EFFECTIVE §§1–2。从振幅权重、Harnack 下界和高频尾到主频限制，给出临界角集中与低频端矛盾。保留 $d≥10^6$ 和 $\beta≤1/48$ 的门槛。中间频率曲率估计另计。

[10-PS9](../StructureCompetition/Lean/Audit/PENCIL_LINEAR.zh.md) 对照 R/G PAIR-OBSTRUCTION §6 式 (8)–(10)。先给定空间、次数后统一选线性比较常数。移动目标罚项的最坏值等于主图误差 $E_*$，满足 $E_7≤E_*≤C E_7$。固定目标的本质上确界只给下界与同时为零的判据。

[10-PS10](../StructureCompetition/Lean/Audit/PENCIL_ONE.zh.md) 对照 R/G ONE-DIRECTION §1。对任意有界系数盒，充分负的同一参数尾段上，所有首一中心化 44 次目标具有实解析分解，且主铅笔中至少一个位置来自真实乘积。43 维算术证书由内核计算检验。此处的 $F,G∈V^2$ 指乘积张成，不能据此直接宣称每个元素都是一次乘积。

[10-IG2](../StructureCompetition/Lean/Audit/ISOLATED_GAPS.zh.md) 对照 R/C ISOLATED-GAPS §§1–3 的规范化、判据、有界性与按指定次数的真实乘法。两族的联合漏点在且仅在 $|m-m_*|<1/2$ 时出现，等号属于真实读出。前 27 源四关通过。[10-IG3](../StructureCompetition/Lean/Audit/ISOLATED_GAPS.zh.md) 对应 §4，任意两步在 57 个普通系数中最多使用 56 个实标量，半代数投影和代数独立秩给出闭包零测。初始状态放开折叠等式，结论也控制严格遵守原条件的子集。

[05-PK](Packing/README.zh.md) 对照 R/G SHIFT-DISPERSION 及 PROB-PACK 式 (1)、§§2、5。命名空间 `MultiplicationBudget.Packing.Scale`。对每个 $c<1$ 固定 $h≥12$，全体充分大的 $m$ 及 $r≥m^2-cm^2/\log_2m$，由无非零有理恒等式，`necessary` 取得未特化的原始分布及可延伸状态。`Law.powers` 对所有 $L≥C_h\log_2m$ 给独立和的单点概率上界 $m^{-2-3/(4h)}$，单次上界 $32h/m$。取 $g=\lfloor m/h\rfloor$。在 $m-g$ 步任意可达状态中，若其中超过 $r$ 的主元子集至少有 $a$ 个元素，$2a≤g$，且 $(m^2+4m+1-r)(1+3J)<a^2$，则 `unavoidable` 给出 $J$ 个不共端点的等差有序对。采用有限傅里叶核证明分散界。四关通过，独立抽样与自适应延伸之间的耦合另证。

[05-PL](Pools/README.zh.md) 对照 R/G PROB-PACK §§2–5。`MultiplicationBudget.Pools.Scheme.success` 在逐层显式宽度、倍增、原子与费用条件下，从任意满足 Branches 的选择系统取得同一可达终点和至少 $a$ 个大于 $r$ 的枢轴，排除 $H+1$ 对端点全异的同差有序对。`blocked` 把构造用于真实无恒等式分支，推出在相应有效性和层数条件下必有 $a^2≤(\mathrm{totalCost}(m)-r)(1+3(H+1))$。两项的[第三关](Audit/POOLS_REFEREE.zh.md)和[第四关](Audit/POOLS_BLIND.zh.md)均通过。

[05-SL](SharpLimits/README.zh.md) 对照 R/G PROB-PACK §6。`MultiplicationBudget.SharpLimits.identity` 对每个实数 $c<1$、所有充分大的 $m$ 与一切 $r≥m^2-cm^2/\log_2m$，给出恰好 $r$ 次的全部输出共有的非零有理恒等式。`equivalent` 对逐点夹在 $d,D$ 之间的任意自然数序列 $a$ 证明 $m^2-a(m)\sim m^2/\log_2m$。`gap_small` 给出 $D-d=o(m^2/\log_2m)$。首项通过四关，不据此断言两边界相等或决定下一阶。

[05-DO](DiffuseObstruction/README.zh.md) 对照 R/G PROB-PACK 首段及 §§1–5。`MultiplicationBudget.DiffuseObstruction.impossible` 排除门数趋于无穷的独立输出序列，假设总剩余费用为 $O(n^2/\log_2 n)$，尚有正比例未用预算时已有实权分布，原子至多 $C_0/n$，任意 $L≥C\log_2 n$ 个独立样本之和的点质量至多 $n^{-2-η}$，$η>0$。见[审查](Audit/DIFFUSE_OBSTRUCTION_REFEREE.zh.md)与[独立复现](Audit/DIFFUSE_OBSTRUCTION_BLIND.zh.md)。

[05-RD](RawDispersion/README.zh.md) 对照 R/G SHIFT-DISPERSION 式 (1)。`MultiplicationBudget.RawDispersion.arbitrary` 对给定 $c<1,ε>0$ 选 $0<γ<\min(1,ε)$ 及三个正常数。对所有充分大的 $n$、任意满足独立系数及 $(n^2+5n+1-r)\log_2 n≤cn^2$ 预算的无冗余程序，得到第 $\lfloor(1-γ)n\rfloor$ 个前缀的正次数分布，满足两类原子界。`uniform` 允许同一分布用于一个区间中全部切口。[第三关](Audit/RAW_DISPERSION_REFEREE.zh.md)和[第四关](Audit/RAW_DISPERSION_BLIND.zh.md)通过。

[05-PJ、05-LF、05-RF](RecordedFlags/README.zh.md) 对照 R/G LOCAL-FLAG、PROB-PACK §1 及 ENERGY 的单门估计。`MultiplicationBudget.ProjectiveSections.ordinary_pair` 在保留给定前缀的特化中给出 $2|D|≤c_i+\operatorname{rank}(dx',dy')+2$。[LocalFlags](LocalFlags/README.zh.md) 的 `local_flag` 将高行和无法抵消的缺行计为 $ℓ$。`RecordedFlags.recorded` 在原始程序指定时刻和给定估值记录上同时得到普通选择、两级剔除上限 $p,q$，满足 $ℓ+p+q≤c_i$。第二次剔除集合可依赖首项。每一个保留的输入对有完整延伸，后续新枢轴允许改变。三包通过四关。

[09-E19](../StructureCompetition/Lean/Audit/BINARY_FORMS.zh.md) 对照 R/C BINARY-EFFECTIVE §3 和 BINARY-ASYMPTOTIC。中间区间的严格曲率界与两端排除合并，`StructureCompetition.BinaryForms.effective_ratio` 得到 $d≥10^6$ 的有效分类，`asymptotic_ratio` 随之成立。已对照[独立数学核对](../StructureCompetition/Lean/Audit/BINARY_FORMS_RATES_REFEREE.zh.md)与[独立重建](../StructureCompetition/Lean/Audit/BINARY_FORMS_EFFECTIVE_BLIND.zh.md)。子列极限的原证明路线未另行逐步转写。

[09-AN1 至 09-AN5](../StructureCompetition/Lean/Audit/ANGULAR.zh.md) 对照 R/C ANGULAR。由适当齐次满射取得辐角提升，判定输入点的开性、最大开限制与非平凡竞态的最低次数，覆盖闭扇形和六次例的转折角。止于 `ExactAngle`。分块代价与欧氏误差留至后续轮。

[10-PS11](../StructureCompetition/Lean/Audit/PENCIL_TARGET.zh.md)、[10-PS12](../StructureCompetition/Lean/Audit/PENCIL_UNIQUE.zh.md) 和 [10-PS13](../StructureCompetition/Lean/Audit/PENCIL_GENERIC.zh.md) 对照 R/G PENCIL-SELECTION。在每个中心首一实 44 次目标上，`one_pair_every_direction` 先选同一弱分解，此后任意方向可保留整个组合、两因子的高位和任意指定的分离下界。`pencil_selection` 给原平面唯一的真实位置与整体代价。`generic_individual_and_shared` 对一般目标给八维空间中单独最坏代价六、整体代价七。不能据单独实现把两个真实读出放进同一六门程序。

[10-IG4 至 10-IG6](../StructureCompetition/Lean/Audit/ISOLATED_GAPS.zh.md) 对照 R/C ISOLATED-GAPS §§2–6。对严格的基本折叠模型和加入任意头部、斜率的联合模型恢复普通变量与误差。零误差当且仅当 $|m-m_*|≥1/2$。式 (8) 的四个整数证书由内核检验。44 到 56 次的实际一步延伸有 57 维普通开像。式 (9) 添加的真实程序族另计。

[05-CS1](StableProfiles/README.zh.md) 和 [05-CS2](CostFlatness/README.zh.md) 对照 R/G COST-STABILITY §§1–3。`MultiplicationBudget.StableProfiles.Sample.estimates` 给所选普通门的重叠与未来偏差估计，不要求平坦性。`MultiplicationBudget.CostFlatness.flatness` 对非空子列、$K\ge1$、可测支撑集上的有限平方误差与 $\sigma\le1$，给出总时间偏差至多 $3181 NK\sqrt{\sigma}$。中间跳过的门仍可出现在旧枢轴中。

[05-CS3](CostTransport/README.zh.md) 对照 R/G COST-STABILITY §4。`MultiplicationBudget.CostTransport.cost_stability` 显式构造将归一费用经验分布耦合到 $[0,2]$ 上均匀分布的概率测度，$W_1\le3187\sqrt{\sigma}$，全部实区间的概率差不超过 $226\sigma^{1/4}$。同一费用重复出现时保留其重数。

[05-CW](CostWindows/README.zh.md) 对照 R/G SECOND-TERM §3 式 (9)、ROLLING-POOLS §2。`MultiplicationBudget.CostWindows.localized` 在两个真实枢轴切口间恢复费用，额外开销至多 $4KD+\sum(c_i-\ell_i)$。`qualified` 在两个切口均满足阻挡条件、$K\ge1$、$0<\theta\le2$、$c_i\ge\ell_i$、$4N'\ge3|W|+8D$ 且总误差含开销不超过 $(\theta/3616)^4(3|W|K/4)$ 时，对包含时段内入选普通门的窗口 $W$ 给出至少 $\theta|W|/8$ 个候选。四包的独立数学审查与重建分别列于[实测记录](FORMALIZATION_STATUS.md)。

[05-WR](WitnessRows/README.zh.md)、[05-WS](WitnessSampling/README.zh.md) 和 [05-WC](WitnessCodes/README.zh.md) 对照 R/G SUMSET-WITNESSES §§1–4。$|A|=|D|=N$，$A$ 的非零差重数至多 $M$。$17|A+D|<N^2$ 且 $2NM\le R^2$ 时，`MultiplicationBudget.WitnessRows.extraction` 给超过 $12N^2$ 个和、交叉差的表示数都不超过 $R$ 的见证。$h\ge3$ 且 $2048h^4M\le N$ 时，`WitnessSampling.polynomial` 从小和集假设抽取 $h^2$ 个有向对，全部端点互异。`WitnessCodes.simultaneous` 在统一联合概率假设下证明，成功且存在违例的概率趋于零。结论同时覆盖全部符合大小与重数要求的 $A$ 及后来选取的所有等大整数集 $D$。

[05-TT](TerminalTests/README.zh.md) 和 [05-TR](TerminalTree/README.zh.md) 对照 R/G SECOND-TERM §4、PROB-PACK 的终端比较。`MultiplicationBudget.TerminalTests.Ready.extract` 从同一可达状态抽出高枢轴集合 $A$，对每个之后选取、基数至少 $a=|A|$ 的自然数集 $D$ 给出 $a^2\le17|A+D|$。`Ready.necessary` 在截面余量和费用限制下给出 $a^2\le17e$。`MultiplicationBudget.TerminalTree.obstruction` 将同一可达前缀上的单一来源接到这个矛盾，具体要求包括轻原子、配对和上界、卷积原子上界、试验的联合概率预算、足够的可用门及截面余量。完整定量条件见 [Main](TerminalTree/Main.lean)，这些条件仍须从渐近参数和真实程序取得。

[05-K10](KhanSieve/README.zh.md) 对照 R/G KHAN-SIEVE §§1–4。`MultiplicationBudget.KhanSieve.independent_lt` 对每个 $m\ge10$ 的独立输出给出 $r<m(m-1)$，`rational_obstruction` 和 `closed_identity` 对每个 $r\ge m(m-1)$ 给出同次精确可达集及其闭包上的非零有理恒等式。`nowhere_dense`、`independent_separation` 与 `some_separation` 处理无处稠密与正距离。`real_lt` 和 `algebraic_lt` 同时接到实边界和代数边界。详见[路径和末两门的数学审查](Audit/KHAN_SIEVE_REFEREE.zh.md)及[独立复验](Audit/KHAN_SIEVE_BLIND.zh.md)。

[05-FP](FrequencyPacking/README.zh.md) 和 [05-DF](DiscreteFourier/README.zh.md) 对照 R/G WEIGHTED-FOURIER §§1、3 和 PIVOT-CONCENTRATION §3。`MultiplicationBudget.FrequencyPacking.simultaneous` 对非负权重、固定复中心和严格过半的相位检验，证明 $|\xi|\le1/(4M)$ 内的共同通过集测度至多 $M^{-1}2^{-|\cup_{k\in U}\{k,k+1,k+2\}|}$。`MultiplicationBudget.DiscreteFourier.interval_probability` 对任意非空有限均匀空间上的整数变量给出半径 $M>0$ 的小区间概率至多 $16M\int_{|\xi|\le1/(4M)}|\phi_X(\xi)|\,d\xi$。另有精确点质量反演和独立重复。

[05-FS](FourierSharing/README.zh.md) 对照 R/G WEIGHTED-FOURIER §1。`MultiplicationBudget.FourierSharing.reduce` 处理两两不交、共用指定首来源的有限组。在 `Groups`、`Scale` 的大小条件下，保留原实指数 $h_i\ge2^{71}L_i\log_2 L_i$，构造整数变量 $Y$。若 $\lceil64t\rceil$ 次独立并集抽样与 $Y$ 的独立和各点质量至多 $b$，则加权积分至多 $b+12(t/P)2^{-T}$。该步尚需下游证明适当的 $b$。

[10-45-FIN](Audit/PairCharts45/README.zh.md) 对照 3ffef6ae 的 G/NIL-PAIRS-44-CHECK。两素域上复算有限点的导数矩阵、核方向二次项、替换列后的左右逆和法向子式。仅为输入证书的算术复核，未计入 Lean 完成项。真实计数仍依赖实分支、局部穷尽性与严格守卫。

[05-MS](MinimumSample/README.zh.md) 对照 R/G WEIGHTED-FOURIER §2。`MultiplicationBudget.MinimumSample.integrate_minimum` 取非空有限均匀空间上的自然数单射 $x$，$N$ 为其基数，$Y$ 为独立的有限整数变量。若 $t\ge4$、$N\ge2t$、$64t\le q\le65t$，且对每个样本值 $z$ 和整数中心的半径 $z$ 区间，$Y$ 的质量不超过 $2^{25}2^{-T+8t(d(z)+1)/N}$，则 $q$ 次独立 $x$ 抽样与 $Y$ 之和的点质量不超过 $2^{37}(t/N)2^{-T}$。其中 $d(z)$ 只计严格小于 $z$ 的样本。

[05-WA](WeightedActivation/README.zh.md) 对照 R/G WEIGHTED-FOURIER §3 式 (5)、(6)。`MultiplicationBudget.WeightedActivation.integral_bound` 对满足指定逐点惩罚条件的可积实函数和闭单位盘内的相位中心，以独立激活率 $1-e^{-r_k}$ 得到带宽内积分上界 $2^{20}\mathbb E(2^{-|J(V)|})/M$。每个 $r_k$ 非负。$J(V)$ 取已激活桶的三格并。

[06-56-COEFF](Audit/EightFlags/README.zh.md) 对照 R/G EIGHT-FLAGS §5、PREFIX-56 §1、LOW-NORMAL-SELECTION §2。逐项核对原稿 32 张图的完整系数雅可比，各找到一个模 1009 非零的 57 阶子式，并按选出的逆矩阵回读三次方向对应的四次斜率变化。11 个非零编号与原稿一致，另 21 个点的一阶值均为零。后者尚未仅凭此得出全域恒等式。该项是候选算术证据，未计入 Lean 验收。

[07-P、07-H](../StructureCompetition/Lean/Audit/PROPER_REALIZATION.zh.md) 对应研究树 `9cb44924` 的 PROPER-CORE 全文和 STABLE-CORE §1 的适当实现。命名空间 `StructureCompetition.Triangulation`。给定连续半代数图，`canMark` 经维数归纳构造兼容标记，`proper_minimum_and_homotopies` 对固定像闭包同步实现全部菜单最小值、正层和两类分量的三种同伦等价。`proper_realization` 对固定的闭半代数目标、任意给定开放限制实现正层结论。第二十五轮严格编译及公理重放通过。[独立审读](../StructureCompetition/Lean/Audit/TRIANGULATION_REFEREE.zh.md)记录固定目标差别。

[07-L、07-D、07-N、07-E](../StructureCompetition/Lean/Audit/CHAPTER7.zh.md) 对应研究稿 PROPER-CORE 总定理与 §1、STABLE-CORE §§1–2、INTRINSIC §§1–4。命名空间 `StructureCompetition.Triangulation` 下的 `proper_fixed_target` 与 `proper_largest` 将三个投影的同伦结论扩展到任意给定闭半代数目标；`uniform_vanishing`、`glaeser_distance` 和 `sharp_count` 分别给出统一总次数界、空纤维距离无穷的判据和最小菜单确切基数。开满射反例、极大成员与两个范数及三次族的真实误差见章节索引。独立重建及审稿四关通过。
