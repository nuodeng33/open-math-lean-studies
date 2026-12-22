# 第十章 · 二阶矩比较

固定研究版本 [MOMENT-COMPARISON.md](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/StructureCompetition/MOMENT-COMPARISON.md)，Git 对象 `6e046d9509581fb28924bce3affaa05cb0970406`。命名空间 `StructureCompetition.MomentComparison`。接收与发送空间只要求各自是有限维实内积空间，允许维数不同。要求有单位目标的结果注明空间非平凡。

## 第一批 · 原稿 §1 极值与 §2 的矩阵空间

[Directions](../StructureCompetition/MomentComparison/Directions.lean) 把 K 定义成真实空间内的闭集，要求全实数伸缩不变且张成全空间。联合误差 E 取单位球面到 K 的实际距离的上确界。每条可用直线上的最短距离给出
\[
 d(x,K)^2+\langle x,u\rangle^2\le1 .
\]
张成性排除单位向量整体正交，故 $E<1$。等号定义最近单位方向，允许两种符号。紧性给出最坏方向及相应的最近方向。

[Rayleigh](../StructureCompetition/MomentComparison/Rayleigh.lean) 与 [DualBound](../StructureCompetition/MomentComparison/DualBound.lean) 处理自伴算子。设 $R=E^2/(1-E^2)$。在 K 上非负、在整个空间上由 $bI$ 控制的 Q 满足 $\lambda_{\min}(Q)\ge -bR$，其中 $b\ge0$。选最小本征向量 x，将最近方向正交分解再作估计即可。也可以取 $b=\max(0,\lambda_{\max}(Q))$。

[Extremal](../StructureCompetition/MomentComparison/Extremal.lean) 的 `dual_max` 构造 $Q_p=I-pp^t/(1-E^2)$，在任意最坏方向 p 处达到 $-\lambda_{\min}(Q_p)=R$。当 $E^2\le1/2$，`dual_max_unit` 再加算子范数至多一。一般情形可用 $(1-E^2)Q_p$ 得到算子范数至多一的检验矩阵。`dual_compact` 给出可行集紧性。[Contacts](../StructureCompetition/MomentComparison/Contacts.lean) 的 `dual_equality` 覆盖最小本征空间的每个单位向量和它的每个最近方向，后一方向的正交分量由 Q 固定，且该方向上的二次型值为零。

[TracePair](../StructureCompetition/MomentComparison/TracePair.lean) 先在所有对称算子中用迹配对，再由单射和维数相等构造到实对偶的线性等价。任意线性映射的拉回由此得到，`quad_pull` 对真实外积直接成立。[Spectral](../StructureCompetition/MomentComparison/Spectral.lean) 用实特征基还原任意对称算子。[Nuclear](../StructureCompetition/MomentComparison/Nuclear.lean) 将核范数定义为全部特征值绝对值之和，`nuclear_attained` 和 `nuclear_max` 给出达到对偶上界的符号算子。正半定时此范数等于迹。

本批 8 个模块与 94 条具名证明有[独立数学审查](MOMENT_DUAL_REFEREE.zh.md)和[独立复现](MOMENT_DUAL_BLIND.zh.md)。本批范围止于核范数，矩锥闭性、映射比较和采样问题另列。
## 第二批 · 矩锥、比较与取等条件

[Reduction](../StructureCompetition/MomentComparison/Reduction.lean) 的 `Conic.bounded` 用实线性关系消去一个非负权重。既保留每个标签，也保留原和，最后的项数至多为向量空间的维数。[Moments](../StructureCompetition/MomentComparison/Moments.lean) 的 `finite_moments` 把权重的平方根吸收到方向，故每个可达矩都可写为至多 $\dim\operatorname{Sym}(X)$ 个实际外积之和。[Closed](../StructureCompetition/MomentComparison/Closed.lean) 利用迹等于所有方向的模平方和，证明有界迹的截集紧致并得到整个矩锥闭性。[DualCone](../StructureCompetition/MomentComparison/DualCone.lean) 由线性分离和迹对偶给出双极判据、正向包含与对偶包含的等价及秩一成员的反向恢复。

[Induced](../StructureCompetition/MomentComparison/Induced.lean) 的 `mass_minimal` 在全体对称矩阵上定义核范数诱导的算子成本，拉回的算子范数由此控制。[Comparison](../StructureCompetition/MomentComparison/Comparison.lean) 允许发送端输入为任意正半定矩阵，映射只需把可达矩锥送入另一可达矩锥。目标端最坏方向的外积可以只在有限和的闭包中。若成本上限为 C，则 `comparison` 同时给出
\[
 E_L^2\le C R_K,\qquad E_L^2\le 1/2\Rightarrow R_L\le C R_K.
\]
`compare_errors` 在后者且 $C\ge1$ 时推出 $E_L\le\sqrt C E_K$。无统一成本的版本只传递零误差。[Conditioning](../StructureCompetition/MomentComparison/Conditioning.lean) 将式 (6) 的近似条件推广到每个费用限制内的闭包，零值单独处理。

[TraceEquality](../StructureCompetition/MomentComparison/TraceEquality.lean) 与 [Transport](../StructureCompetition/MomentComparison/Transport.lean) 的 `transport_equality` 从精确和达到等号推出每个非零成本项的整个像空间落在拉回的最小本征空间。任一这样的单位本征向量一定最坏，其任意最近方向都给出零配对。对该矩的任一正分解，每个非零、正权原子归一化后都是目标的最近方向，符号由平方吸收。[Reverse](../StructureCompetition/MomentComparison/Reverse.lean) 的 `reverse_distance` 只要求精确表示及正接收误差，提取至少一个映射达到反向谱阈值。闭包情形 `reveals_closure` 使用任意严格小于阈值的正数。

## 第二批 · 采样和核范数距离

[Hull](../StructureCompetition/MomentComparison/Hull.lean) 在多一维的向量中记录权重总和，由锥约化推出有限维紧集的实际凸包紧致。[Disk](../StructureCompetition/MomentComparison/Disk.lean) 与 [Gauge](../StructureCompetition/MomentComparison/Gauge.lean) 由分离定理得到极集判据，证明单位集合凸包包含半径 $\sqrt{1-E_K^2}$ 的球，每个最坏方向都达到规范平方最大值 $1/(1-E_K^2)$。

- [best_noise](../StructureCompetition/MomentComparison/Noise.lean) 和 [sampling_minimum](../StructureCompetition/MomentComparison/Sampling.lean) 的实际命名空间为 `Cone`。式 (7) 的两个最小值均等于单位方向 p 的规范平方。涉及单位方向的优化假设原空间非平凡。一般随机输出用 Bochner 积分，均值固定为 p，二阶矩有限。分布版本在有限维空间的 Borel 可测结构上陈述，`sampling_lower` 适用于任意概率空间。[Distribution](../StructureCompetition/MomentComparison/Distribution.lean) 还从任一可达矩反向构造原子概率分布。
- [Physical](../StructureCompetition/MomentComparison/Physical.lean) 以实际方向凸包的内部代替原稿的基底余项修正。若实际输出集实数伸缩不变且闭包是 K，则任意严格大于规范的半径都能在该半径上有限采样、精确保持均值。得到相同下确界，不要求在实际集合内取到。
- [Distance](../StructureCompetition/MomentComparison/Distance.lean) 的 `distance_maxima` 在 $E_K^2\le1/2$ 时分别对单位方向外积和全部迹一正半定矩阵给出式 (8) 的同一最大值 $R_K$。距离允许矩锥中任意元素。

累计 29 份业务源和 233 项公开目标通过作者侧机验及[独立复验](MOMENT_COMPARISON_BLIND.zh.md)。原稿 (9)、(10) 及 §6 另列。应用到特定的多项式预算仍需给出映射及生成条件。

## 第三批 · 最优矩结构和带缺陷的比较

[Excess](../StructureCompetition/MomentComparison/Excess.lean) 的 `Cone.excess_identity` 分解核范数超额。若 p 是最坏单位方向，$E_K^2<1/2$ 时，[Mixed](../StructureCompetition/MomentComparison/Mixed.lean) 的 `Cone.optimal_iff` 同时给出必要性和充分性。最优矩满足 $Zp=p$ 与 $\operatorname{tr}Z=1+R_K$，可用朝向 p 的接触方向作加权分解。[Balanced](../StructureCompetition/MomentComparison/Balanced.lean) 的 `Cone.all_covariances` 保留 $E_K>0$。在 $E_K^2=1/2$ 的端点，负部迹前面的系数消失，不能据此推出负部为零。对满足严格接触缺口的项，`inactive_mass` 的总质量控制仍含此端点。

[Defect](../StructureCompetition/MomentComparison/Defect.lean) 从 (11) 推出迹伴随的下界，缺陷项为 $(1+R_K)b$。[Triple](../StructureCompetition/MomentComparison/Triple.lean) 在接收空间对称矩阵维数上多加两维，保留矩阵、加权误差和成本。输入可取整个发送空间的单位向量。[Uniform](../StructureCompetition/MomentComparison/Uniform.lean) 从逐方向逐精度的有限表示推出闭包上的一致费用界，允许测试集不闭。[Power](../StructureCompetition/MomentComparison/Power.lean) 给定幂次费用界时，在半精度上消化缺陷系数，再推 (13) 与误差幂律。仅从半代数性推出费用包络的步骤另列。

本轮共 40 份业务源、287 条具名证明。新增 32 份相对于首批的[独立数学审查](MOMENT_EXTENSION_REFEREE.zh.md)已通过，新增于 Distance 后的部分仍需独立重放。

## 第四批 · 半代数情形的自动幂界

固定一族映射与缺陷上界对 A 和测试集 T。令 $E_K,E_L$ 为发送端和接收端的单位球面误差，$R_K=E_K^2/(1-E_K^2)$。[PolynomialTests](../StructureCompetition/MomentComparison/PolynomialTests.lean) 到 [CostTests](../StructureCompetition/MomentComparison/CostTests.lean) 用平方内积刻画算子范数约束，依赖可取到的对偶最大值处理核范数严格不等式。诱导范数的图通过所有上界刻画，适用于零空间。

[Entry](../StructureCompetition/MomentComparison/Entry.lean)、[SemiCone](../StructureCompetition/MomentComparison/SemiCone.lean) 保留三个加权量，项数至多为接收对称矩阵空间维数加二，允许空和。[SemiTests](../StructureCompetition/MomentComparison/SemiTests.lean) 消去所有表示变量及测试方向，由[实投影与幂次界](REAL_PROJECTION.zh.md) 推出 `Generates.envelope`。此处只依赖 A 与 T。

[Automatic](../StructureCompetition/MomentComparison/Automatic.lean) 的 `Approximates` 按式 (12) 原量词，允许任意项数和权重。若 A 与 T 半代数，T 在单位球面上且满足 (12)，`semialgebraic_comparison` 给出常数 $C≥1$ 和非负整数 $a$。对其后任意满足 (11)、T 中存在接收最坏方向的两个锥，
$$
E_L^2≤ε+Cε^{-a}R_K \qquad (0<ε≤1).
$$
若 $E_K^2≤1/2$，则 $E_L≤\sqrt{1+C}\,2^{1/(2+2a)}E_K^{1/(1+a)}$。精度减半的因子已吸收进 C。[ExactTransfer](../StructureCompetition/MomentComparison/ExactTransfer.lean) 的 `semialgebraic_exact` 将零缺陷情形直接接到所有无统一费用上限的正半定输入和之并的闭包。

[反例](../StructureCompetition/MomentComparison/SmallDefect.lean) 在实直线和两个坐标轴之间取 $Z↦t\operatorname{tr}(Z)pp^t$。$t$ 可任意小，权 $1/t$ 可任意大。每个单位方向均可精确生成，但对任意有限表示，核范数误差加加权缺陷至少为 1。发送误差为 0 而接收误差平方为 $1/2$。

累计 52 份业务源、341 条目标。接续的[第三关](MOMENT_AUTOMATIC_REFEREE.zh.md)和[第四关](MOMENT_EXTENSION_BLIND.zh.md)通过。原稿中三个具体求值问题的映射构造仍是应用条件。
