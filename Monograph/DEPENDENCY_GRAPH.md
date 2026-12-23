# 命题依赖与缺失接口

编号见 [台账](THEOREM_LEDGER.md)。箭头表示证明所需的输入方向。本表标明必要的证明路线，实际完成边界以逐项台账和机器报告为准。研究稿目录缩写见 [计划](MONOGRAPH_PLAN.md)。

## 第六章的输入边界

`Monograph/Lean/LocalConvexity.lean` 只依赖 `Std`。[真实电路连接层](Legacy4371/Connections/LocalConvexityBridge.lean) 导入原件。`inputs_iff` 中只剩三个七门和两个八门输入。第一条局部凸性等价可由三个七门输入单独推出。

|`Inputs` 字段|来源与构造|本轮连接及仍需证明的事项|
|---|---|---|
|maximum|G TYPICAL-COST §1，L MultiplicationDichotomy 的六门特例|已从同次稠密和相对缺口的否定等价推出。任意预算最大值都可取到。|
|covered20、covered30|G TWO-HOLES、01-30|已证明。30 次逐点精确可达。20 次只需稠密，改动第九次系数后至多一个参数值未由构造覆盖。|
|covered42、covered55|G SEVEN-42、EIGHT-55|分别给出任意实 42、55 次目标的七、八门程序。|
|missing31、missing43|01-D 的缺次引理、G SEVEN-FLAG|六门 31 次已由次数排除连接。七门 43 次须证相对补集非空。单个无法精确计算的目标不足以推出缺口。|
|upper|G SYNTHESIS、TYPICAL-COST §2|已有一般 d≤D，五至八门 D 上界分别为 20、32、46、61。只余七门 45、46 和八门 57 至 61 同次非稠密，保留任意升次抵消。|

`06-B → 06-M → 06-D → {06-F, 06-S} → 06-I`，另有 `06-B + 06-D → 06-T`。两条 iff 的逆向证明也保留。证明未使用“可达次数向下封闭”。进一步要从 06-F、06-S 推出猜想，需要真实缺口传递。

## 全长分段与真实程序

[05-SEG](BudgetAsymptotics/README.zh.md) 的相位、八种宽度、模板长度、整数取整及余项控制给出数值长度 R 的二项展开和三阶下界。另一路以受次数约束的真实门、校正门和满秩判据证明 `Regular.through`，经矩形 Horner 给出无条件的 05-QB。把前一路数值改善转成 05-R 的真实程序还需要具体布线与满秩证据。

[05-T](TaperedConstruction/README.zh.md) 走独立的分层链路线。乘积微分、宽度递减和重叠行消元 → 全部校正计费 → 取整与精确覆盖 → 两个边界的首项及二项式的前向估计。无中间次数约束的反向估计仍须单独证明。

## 六乘的实次数

[01-RD](RealDegrees/README.zh.md) 复用 01-30 的全系数卷积、区间差商与局部到全次数缩放。三角换基后独立检验每个新程序，既不依赖 32 次实像稠密也不假定稠密次数向下封闭。再由 [01-SPEC](Spectra/README.zh.md) 的逐层增移、GeneralChain、幂链和有理代数障碍给出六门的逐次数结论。

## 复系数同次闭包

01-J34 与三图实开像分别给出复系数代入单射。Chevalley、零点定理和最高次槽非零给出 [01-CX](ComplexChart/README.zh.md) 四图共同的主开集，再由多项式唯一性推出复同次稠密性。实同次闭包仍需实参数。

## 其余证明链

|链|依赖方向|首要接口或分歧|
|---|---|---|
|同次与环境闭包|六门原始程序 → 01-30、缺 31、超过 32 不稠密 → 01-D。32 次小首项邻域 → 01-31 → 01-E。Jacobian 开像 → 01-Z|全输出嵌入要保留到 64 次，不能由 01-E 或 01-Z 反推 32 次实同次稠密。|
|A、B 与 C|原始门 → 规范形与有理逆 → 纤维。A 位移四行 → 02-Q。B 仿射秩 → 03-R。反射束的完整正规位质量分解 → 历史奇偶算术。|有序与无序、局部守卫和商需分别追踪。03-R 不能替代无穷分区。[B 审计](ABC/B_PARITY_AUDIT.zh.md)|
|双读出|G MEAN-PAIR、PAIR-CHARTS → 五门的 A、B、C 双读出判据 → 给定同一目标优化分解。PAIR-B-BOUND → 04-B。DROP-FLAG、DROP-B → 04-U|C 要求第五门输入为 12+12，不能混用 16+8。闭包前分别约束两个输出次数。|
|一般预算|Hernandez 链式构造 → 05-T。Khan 独立输出 → ROBUST-GROWTH、PROB-PACK、LOCAL-FLAG → ENERGY、COST-STABILITY → ROLLING-POOLS 与 SUMSET-WITNESSES → 05-D 的亏损下界。另由 TRANSFER-FRONT → 05-R|WEIGHTED-FOURIER、PIVOT-CONCENTRATION §3 进入抽样链。05-K 的有限筛不充当 05-D 的前提。|
|八门竞争|EIGHT-FLAGS、PREFIX-56、LOW-NORMAL-SELECTION → 水平与变斜率族 → 06-Q → QUARTIC-COMPETITION §2|先在全约化空间取闭包，再切固定高块。薄历史需单独证明不能填满开放缺口。|
|一般竞态|半代数局部道路连通和有限性、Hardt 平凡化 → 07-C。坏像严格降维 → 07-G → STABLE-CORE 最小呈现 → PROPER-CORE|有限维空间范数等价不能替代半代数输入。|
|有效对称模型|谱分解 → 08-R → 08-E 或 08-L → 真实闭像族 → 08-W。逐点开放与尾谱补全 → 08-M|原始权重为零时方向仍保留。商的连续、proper 和连通纤维不保证开放。|
|矩阵多项式与后继|单调分支、闭区间覆盖、谱有序性、分量闭像 → 08-P → 误差曲线 → CUBIC-MENUS。整数公式与 SPACING → CUBIC-TRANSITION|球面见证至少有一个端点。真实分块映射的乘积开放性和闭像见 08-P3-B1 至 B4。|
|三次相变|08-FM-11 + PathGrid → PathValue → Transfer。固定高度的连续极值 + 整数测试 → FixedLaw → 08-TR-5。精确覆盖 → 08-TR-6|临界高度另经整数测试、连续密度、最优分布和真实矩阵回接，见 08-TR-7 至 14。|
|根式比较|平方类对应的字符独立 → 合并判零 → 清分与整数包围 → 加倍精度终止 → 08-AR-9|可执行求解对两种指数的输出清单相同。|
|共享读出|球面分区下界 + 余维二等角上界 → Grassmann 紧化 → 最优菜单 → 单点密度与连续下逼近|单个读出族的几何假设须逐模型核对。|
|张量与覆盖|接触与循环符号变化 → 09-B。角度提升与稳定分量 → 09-A → WEIGHTED-CUBE|全局与局部最优分开。整数阈值处用严格超界条件。|
|有限库与共享成本|专用两乘积恒等式 + Horner 递推 → 10-X 上界。全系数投影极限 → 平方秩 17 与 23 → 七次式及第六门消去 → 10-X 下界。Grassmann 紧化和有限线性空间并 → 有限菜单正误差|每个目标可重新选择程序不保证共同程序。ISOLATED-GAPS 的比较模型不能作为原始电路反例。|

第八章新连接包括极大区间 → 字母表反链 → 坐标投影 → 分量分类和最小覆盖，以及导数根数界 → 极值夹逼 → 区间排除的闭性 → 共同见证 → 固定次数开集上的算子误差。后一条链不把参数空间稳定性作为前提。

[二阶矩比较](../StructureCompetition/Lean/Audit/MOMENT_COMPARISON.zh.md) 从全读出并的实际距离出发。最小本征向量和最近直线 → 误差比值的精确对偶 → 全部取等方向。对称算子迹配对和实谱分解 → 核范数的极值表示。具体跨预算应用仍须独立构造合适的线性映射。

[矩锥与混合](../StructureCompetition/Lean/Audit/MOMENT_COMPARISON.zh.md) 的迹有界截集紧性给出矩锥闭性，接线性分离和对偶判据。第二条路径由实际凸包紧性、中心内切球与规范得到原子分布，结合任意概率空间的二阶矩下界得到式 (7)，再由谱分解与对偶检验得到式 (8)。[二元型](../StructureCompetition/Lean/Audit/BINARY_FORMS.zh.md) 的实线性型比较和角导数根数给出接触插值和局部平衡，再分小支撑和三线以上的情形。

[第一章原始入口](Original32/README.zh.md) 的直接依赖来自 Legacy4371、Extensions、Generic32、Wires32。01-W24 的邻域、原图次数上界和实际计算给 01-OR-T。01-W5 的满射接收缩族判别式和闭包得到 01-OR-R。两条均不依赖 B 的泛型次数奇偶。

[05-E](ReverseBounds/README.zh.md) 从无有理恒等式与真实可达约束产生域点，按先后次序删去冗余乘积，逐门追踪扩充的枢轴与记录域。能量不等式和密度截断给二次上限下的反向界。与 05-T 合成 05-CAP。05-TAIL 保留高次枢轴计数项，接无上限模型时必须另证该项可控。

[07-QE](../StructureCompetition/Lean/Audit/REAL_PROJECTION.zh.md) 由完整导数符号族、伪余式降次及向量空间逐生成元消去得到实投影。它为 10-M 的表示费用测试及 07-C 的相对邻域提供量词消去。10-M 的接触和超额用谱正负部分解，带缺陷的传递再由三元组锥约化与紧性把逐点费用转为每一精度的一致费用。

[05-K14](KhanBounds/README.zh.md) 与 [05-CUT](CutRanks/README.zh.md) 共同使用 05-E 的代数独立域点。第一条逐门归一化并合并两个方向的强制行和末门取余。第二条以有理导子恢复系数变分，通过切口秩、前缀能量及高次移位约束得到超线性亏损。两条均允许任意中间升次与抵消。

[07-QE 到 10-M-6b](../StructureCompetition/Lean/Audit/MOMENT_COMPARISON.zh.md) 由矩阵范数的量化表达、有限维锥约化、半代数投影和可行费用的根界推出 (13)，再接前批误差估计。零缺陷时谱分解保持成本。有限符号测试还给 [07-S](../StructureCompetition/Lean/Audit/SEMI_GEOMETRY.zh.md) 的截面与开放性。10-PS 的真实程序与 ThreeShared 的整空间旗障碍在 [10-PAIR](../StructureCompetition/Lean/Audit/PENCIL_GUARDS.zh.md) 合流。

[第七章半代数证明链](../StructureCompetition/Lean/Audit/SEMI_GEOMETRY.zh.md) 中，07-S 经区间选择、向量选点、边界曲线给路径与局部连通。相对开放分块推出 07-C 的稳健输出稠密。由半代数投影、线性投影维数与截面分离给 07-G 的严格降维。07-C、07-G 接原有菜单支配和统一实现证明，得到 07-M。可用 `Presents` 和 `presentation_adaptive` 将半代数表示条件与各章原有比较接合。普通连续满射的下界和半代数表示的极限密度须区分。

第 5 章 [Variations](Variations/README.zh.md) 从 ReverseBounds 的代数独立域点、CutRanks 的特征零导子和系数变分，得到同一程序的任意子集费用与总预算。稀疏抽行与移位独立性增长受切口秩约束，故可不预设最大中间次数而得到实输出的有理障碍。再接 TaperedConstruction 的正向构造，夹逼实边界与代数边界的缺口量级。

第 5 章 [ShiftProfiles](ShiftProfiles/README.zh.md) 以前置的 Variations、CutRanks、ReverseBounds 及 TaperedConstruction 为依赖。沿层号自适应调整移位宽度，对同一独立输出的总费用计入局部损失，比较丰富层和末端独立族的大小，得到原模型下极限至少二分之一。

第 10 章 TranslatedMatrices 从普通单项式平移、主元插值和衰减测试出发，经极化与最高反对角线消元得补块消失。小秩正性再给共同支撑，测度版通过限制积分与可数稠密方向转移。PencilSelection 的一般寄存器、记录域和七门筛选接回双标记主图，配合第 7 章实投影与符号测试，关闭零测例外假设。IsolatedGaps 引入同一程序语义与对数行，单独记录比较模型。第 9 章临界线乘积与弧交错接平方根下界，独立于总分类。

第 5 章 [Specialization](Specialization/README.zh.md) 用 Variations 的任意门子集计费和域点，在赋值子环内逐步延伸枢轴状态。切口约束保留同一点、前缀、可达集合及费用，为后续 Packing 的频率分散和 Pools 的动态抽样提供输入。

第九章 BINARY-CODIM-ONE 的三角乘积和圆盘提升分别给平方根及对数下界，BINARY-EFFECTIVE 另取允许量、频率集中和局部成对差分。第十章从固定次数的零集避让接七门主图的移动目标线性比较，另一条路径由 43 维区间校验接一方向解析解。IsolatedGaps 用第七章实投影与 PencilSelection 的寄存器、已知系数域、代数秩和零测引理，得到放宽两步延伸的薄性。严格的原模型后续单列。

第五章由 Variations 的任意子集能量界取得分离的主元组。Packing 的有限群特征标核给未特化前缀的独立和界，另一端由 Specialization 的可达状态及 CutRanks 的秩约束强制出现重复差值。两端的连接另见随机池论证。

第五章 [Pools](Pools/README.zh.md) 接收 Packing 的原始分散界与 Specialization 的任意历史可达性。用重抽、碰撞矩和递归比较控制抽样，末两层四元组检验给同一次选择中的高位子集及差值限制。再用 Packing 的同差强制界得到有限参数障碍。

第五章 [SharpLimits](SharpLimits/README.zh.md) 选取同时适用的层数、宽度和费用，联立 Packing 的分散估计与 Pools 的 `blocked`。高次数的统一有理关系给代数边界上界。真实程序下界来自 TaperedConstruction，结合 $d≤D$ 得精确首项和两边界之差的小量估计。

第五章 [DiffuseObstruction](DiffuseObstruction/README.zh.md) 对指定卷积长度以有限频数逼近实权原子，再用 SharpLimits 的数值参数和 Pools 的比较得到有限阻碍。[RawDispersion](RawDispersion/README.zh.md) 从 Packing 的原始前缀分布取真实支撑，沿嵌套前缀保持两类质量上界。

第五章从 Specialization 的特化记录经 ProjectiveSections 的剩余域输入线和共同微分秩进入 LocalFlags 的逐门收费，再由 RecordedFlags 给出指定原记录下的完整延伸。三者共享原程序的费用，不重复扣除普通费用和低位剔除费用。

第九章由二元型的三段频率排除得到显式门槛，另从平面极角和真实开射线得到齐次映射的竞态条件。第十章以同一弱解、可修复方向和唯一真实位置相联，再由五门同次闭包的正距离给个体下界。孤立缺口从实投影的零测界接回原始折叠，式 (8) 的满秩证书与实逆函数定理给一步升阶开像。

第五章将 LocalFlags 的单门收费和 ReverseBounds 的密度配对接入 StableProfiles。CostFlatness 保留原时间顺序，CostTransport 由这一顺序构造二维概率耦合。CostWindows 以两个切口处第 $D$ 大的真实旧枢轴控制支撑和删门费用，再用开区间误差下界恢复候选门数。

第五章从 Packing 的差重数转到 WitnessRows 的和与交叉差，WitnessSampling 抽取不交端点，WitnessCodes 量化所有后选的第二集合。TerminalTests 通过 Pools 的比较试验把多项失效事件同时排除，再以真实切口费用推出必要不等式。TerminalTree 从单一可达来源逐门造出样本，首层宽度取末端宽度的 $16^{d+2}$ 倍。

第五章由 ReverseBounds 的真实历史、末两门联合消元与 KhanBounds 的增长界进入 KhanSieve。十至十三门由保留四个最大枢轴的有限筛排除，十四门起调用 KhanBounds。代数独立输出点由原模型的无恒等式条件产生，闭包上的恒等式由连续性得到。

第五章由严格加权多数得到跨频率的共同点，经相位弦长与二分覆盖得到 FrequencyPacking。DiscreteFourier 以有限均匀空间上的实际随机变量证明整数反演与区间界。FourierSharing 将首组混合的实指数积接到独立整数和的点质量，同时保留积分误差项。

第五章以 DiscreteFourier 的样本卷积接 MinimumSample，同时从 FrequencyPacking 的严格多数界进入 WeightedActivation。两者在下游以短区间概率和积分上界相接。

第七章兼容剖分由 ProjectionAxis 的轴选取、ProjectionBands 的连续根截面、底面测试、Triangulation 的棱柱注入和 ProjectionAxis 的棱柱覆盖给出。用分段伸缩和重心细分完成维数归纳，`canMark` 供给 `bounded_of_mark`。结合 Intrinsic 内的统一幂估计、适当高度规则和标记同伦，得到 [proper_minimum_and_homotopies](../StructureCompetition/Lean/StructureCompetition/Triangulation/ProperRealization.lean)。

第七章的一般闭目标首先经 RelativeLoci 与 RelativeSemi 将稳健域及最大开放限制限制到闭像在目标内的相对内部，再由 FixedTarget 串联兼容剖分与 RelativeMinimum。SharpCount 用有限覆盖取得性把零误差和所有更小正预算的严格下界译为确切覆盖数。[章节证明索引](../StructureCompetition/Lean/Audit/CHAPTER7.zh.md) 列出入口和独立验收。
