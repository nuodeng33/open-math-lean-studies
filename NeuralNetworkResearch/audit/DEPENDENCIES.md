# MAIS Lean 源码、发布包与依赖审计

审计日期为 2026-12-11。范围是以下四个固定 Git 提交、三份公开再现包的内嵌 Lean 项目，以及这些快照中的调用者。提交树、源码导入和发布包成员已实查。没有运行新的全量 Lean 构建，本报告也不把存档的验证日志当成本轮新执行结果。

## 一、分支与发布形态

| 快照 | 固定提交 | 展开的 NeuralNetworkResearch/Formal Lean 文件 | 项目内直接导入 | 默认 Lake 目标和库 |
| --- | --- | ---: | ---: | --- |
| main | 1ec26409a946cbd070d0e712930f9d395a9a957e | 0 | 0 | 无展开的 MAIS Lake 项目 |
| 主研究 | 484f198eb09c8480c90545b23927b538afa51e73 | 44 | 72 | 43 个同名默认目标与库 |
| O45/O51 投稿 | 19f05330e6cc64c0976f92f09a120d40a0387752 | 46 | 75 | 45 个同名默认目标与库 |
| O45/O51 证据 | 6d21d7649b243b2c7e7ec5af9966287e373e45fc | 44 | 72 | 43 个同名默认目标与库 |

计数只覆盖 NeuralNetworkResearch/Formal，项目内直接导入按声明的边计数。完整图见文末。三个展开快照的工具链与清单分别是同一 Git blob c00a5350 和 d38ef08a，工具链为 Lean 4.24.0，Mathlib 固定在 f897ebcf72cd16f89ab4577d0c826cd14afaafc7。

研究和证据的整个 Formal 目录相同。投稿快照在这份目录上新增 MAISO45、MAISO51Global 两个模块并改 Lake 注册。研究与投稿，以及研究与证据，最近共同祖先都是 140589c10738a6475b2de49fbf76e809ba180999。6d21d76 是投稿 19f0533 的祖先，中间只有 e7b7940、19f0533 两次提交。main 和研究、main 和投稿的共同祖先都是 c02acdeff5b1dcde59788b02de752d340f4bae10。当前主研究含后来推进的 O4 证明文件，不能把整个树视作投稿或证据树的替换目标。 [主研究树](https://github.com/nuodeng33/open-math-lean-studies/tree/484f198eb09c8480c90545b23927b538afa51e73/NeuralNetworkResearch) · [投稿树](https://github.com/nuodeng33/open-math-lean-studies/tree/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch) · [证据树](https://github.com/nuodeng33/open-math-lean-studies/tree/6d21d7649b243b2c7e7ec5af9966287e373e45fc/NeuralNetworkResearch)

main 的 1ec2640 提交只更新研究导航。公开的 A4、A5、O5 版本由独立的 PDF、TeX 和再现 ZIP 表达。O45/O51 正式数学出处在 19f0533 的固定手稿与投稿评论。main 引用它们，并没有纳入其 Lean 源码。6d21d76 的 O51 日志保留限时求解器返回 unknown 的仓，且把有理试例和驻值根与全局阈值认证分开。 [main 导航](https://github.com/nuodeng33/open-math-lean-studies/blob/1ec26409a946cbd070d0e712930f9d395a9a957e/NeuralNetworkResearch/README.md) · [论文目录](https://github.com/nuodeng33/open-math-lean-studies/blob/1ec26409a946cbd070d0e712930f9d395a9a957e/NeuralNetworkResearch/papers/README.md) · [O51 证据日志](https://github.com/nuodeng33/open-math-lean-studies/blob/6d21d7649b243b2c7e7ec5af9966287e373e45fc/NeuralNetworkResearch/MAIS-O51/FINITE-ROOT-REPLAY.md)

### 三个发布包的实际源码

用固定 main 的 Git blob 在内存中读取 ZIP。三个包均通过 ZIP 成员 CRC 检查。以下每个内嵌 Lean 文件都与主研究、投稿、证据中的同名源码 Git blob 完全一致。

| 再现包 | Lean 文件 | 包内直接边 | 内嵌目标 |
| --- | ---: | ---: | --- |
| clipped-projections | 4 | 3 | 4 |
| group-decay | 3 | 2 | 3 |
| o5-selection-law | 33 | 65 | 32，加独立执行的 O5KernelCheckpoint |

- A4 的四个模块是 MAISClipping、MAISTiltedPair、MAISAlignment、MAISAlignmentFrontier。A4 包的 SHA-256 为 6c4a86b4d58970884385a78ad7dbe1f96f818df58bf923079c4e0cd3db7bdb96。
- A5 的三个模块是 MAISDecay、MAISDecayObjective、MAISCosetSelection。A5 包的 SHA-256 为 a3898a707c8927714abf1c72ce2101f195482b1a89706ef3d40feab4fdf08914。
- O5 的 33 个文件正好是 O5KernelCheckpoint 的自包含传递闭包。包括 30 个 MAISSelection 模块和 A5 的 MAISDecay、MAISDecayObjective。MAISCosetSelection 从共同的 MAISDecay 分出，O5 不调用它。O5 包的 SHA-256 为 204ce12a0217a31fef3ad78339919f2256eaa375193647a2cbfbd348f832a5f6。

三个包在 Lean 源码上只有 A5/O5 这两个共同模块重叠，合计 38 个不同源码。主研究另外有 MAISCoherence、MAISExtraStorage、MAISO51LocalBoundary、MAISPhaseSymmetry、MAISPlanarCoding、MAISSingleNeuronSpectrum。投稿再新增 MAISO45 与 MAISO51Global。这样的重叠支持在研究源码处共用基础文件，同时保持正式版本的再现包各自可构建。 [main 发布目录](https://github.com/nuodeng33/open-math-lean-studies/tree/1ec26409a946cbd070d0e712930f9d395a9a957e/NeuralNetworkResearch/release)

### O5 验证范围与 Lake 边界

O5 最新发布源码和研究分支的最后一次 Formal 更新均可追至 3a4ce09。O5KernelCheckpoint 的 27 个直接 import 和 30 项 #print axioms 属于检查入口。发布包 README 在普通构建之后另列 lake env lean --trust=0 O5KernelCheckpoint.lean。研究、证据、投稿三套默认目标同样未收录该文件。固定 main 和三个展开快照的根工作流 Lean 矩阵只有 MatrixFormal、ReluResearch，未看到 MAIS 项目或包解压任务。因此应单列“研究项目默认构建”“O5 检查点信任等级零回放”和“仓库 CI”三个验证结论。 [检查点源码](https://github.com/nuodeng33/open-math-lean-studies/blob/484f198eb09c8480c90545b23927b538afa51e73/NeuralNetworkResearch/Formal/O5KernelCheckpoint.lean) · [main 工作流](https://github.com/nuodeng33/open-math-lean-studies/blob/1ec26409a946cbd070d0e712930f9d395a9a957e/.github/workflows/verify.yml#L36)

发布包将 O5 的选择律、两种激活情形、阈值例外与非确定性结论交由手稿的经典论证。Lean 核覆盖列出的能量、径向方程、面的 Taylor/算子、角向估计、有限下降和概率部件。独立检查点汇总公理依赖，不能推出一条已内核验证的完整选择律。研究目录的 O48/O49 Formal README 首段仍有只描述旧块积分的范围文字，同页稍后又链接 O48(1) 和 (2) 的完整 Lean 结果。后续整顿时可顺手合并范围说明，避免用旧段落判定目前验证缺口。 [O5 发布源码与再现包](https://github.com/nuodeng33/open-math-lean-studies/tree/1ec26409a946cbd070d0e712930f9d395a9a957e/NeuralNetworkResearch/release/o5-selection-law) · [研究 Formal README](https://github.com/nuodeng33/open-math-lean-studies/blob/484f198eb09c8480c90545b23927b538afa51e73/NeuralNetworkResearch/Formal/README.md)

Lake 整理可以先保持现有扁平模块名、import 和源位置，压缩重复库注册并保留默认覆盖集合。应分别检查同一固定清单下的普通 lake build、需要显式模块目标时的 lake build +Module，以及显式 O5 检查点。此处仅是验证方案，现有固定快照仍是表中的逐模块配置。发布 ZIP、SHA 和历史回放日志是固定版本记录，开发项目的 Lake 重组不需要重打包这三份发布物。

## 二、稀疏均匀分布的重复与跨课题调用

真正共用的原语是 MAIS.AlignmentFrontier.coordinateLaw (s : ℝ) : Measure ℝ，它是 ENNReal.ofReal s 乘零点 Dirac 加 ENNReal.ofReal (1-s) 乘 [0,1] 上的 Lebesgue 限制。其 inputLaw (m : ℕ) (s : ℝ) : Measure (Fin m → ℝ) 是 Measure.pi 的有限积。MAIS.PhaseSymmetry.featureLaw (S : ℝ) : Measure (ℝ × ℝ) 是同一个 coordinateLaw 的二元 Measure.prod。两种积的载体类型不同，适合作为同一个基础模块内各自命名的构造，保留原名兼容入口。 [coordinateLaw 与 inputLaw](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/Formal/MAISAlignmentFrontier.lean#L17) · [featureLaw](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/Formal/MAISPhaseSymmetry.lean#L22)

| 同类事实 | AlignmentFrontier | ExtraStorage | 其他现有使用 |
| --- | --- | --- | --- |
| 一维概率、支撑 | coordinateLaw_probability :21，coordinateLaw_ae_unit :30 | 同名 :19、:28 | PhaseSymmetry.featureLaw_probability :36 内再算一维概率，coordinate_ae_unit :48 |
| 有限积支撑和连续可积性 | inputLaw_ae_unit :44，continuous_integrable_on_support :53，input_integrable :60 | 同名 :38、:47、:54 | PhaseSymmetry.feature_ae_unit / continuous_integrable :53、:60，O51Global.law_support / continuous_integrable :36、:43 |
| 一维积分混合、有限积边缘及拆分 | integral_coordinateLaw :66，marginal_integral :93，integral_split_coord :103 | 同名 :60、:72、:81 | O51Global.first_coordinate_integral :197 重做边缘及一维积分展开 |
| 二维迭代积分四分量 | integral_pair_mixture :142 | 同名 :95 | MAISClipping.pairExpectation 是接收四分量公式的代数接口 |

这些 Lean 声明中的支撑、积分拆分和 Fubini 可复用，且可以先提取重复的私有证明，不改任何模型定理签名。ExtraStorage 与 PhaseSymmetry 当前导入 AlignmentFrontier，调用集中在分布及其配套引理。把基础层放到两者共同下游之前，可避免仅为概率法则加载带 O48 全模型和倾斜投影的模块。需以删除 import 后逐项重编译确认余下 Mathlib 依赖。O51Global 通过 PhaseSymmetry 获取原始行风险和目标，因此该条依赖仍有实际数学用途。 [ExtraStorage 源码](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/Formal/MAISExtraStorage.lean#L19) · [O51Global 源码](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/Formal/MAISO51Global.lean#L197)

还要区分两个积分接口。MAISPlanarCoding.sparseExpectation 对实数 s 写成 s*f(0)+(1-s)*∫f，MAISClipping.pairExpectation 类似地直接展开为四项。它们没有参数区间假设，真实 Measure 通过 ENNReal.ofReal 截断负系数。在 s 不属于 [0,1] 时不能获得无条件等式。建议保留代数接口，添加带 0 ≤ s ≤ 1 的坐标、二元积和连续函数桥接。O45 的 differenceExpectation 是 X−Y 的另一法则，具有质量 s² 和三角形密度。应通过 differenceExpectation_eq_sparsePair 等桥接家族复用原法则。MAISO45 在 19f0533 只 import MAISPlanarCoding 和 Mathlib Hall；发布的这一版没有借用 O48 模型或 PhaseSymmetry。 [PlanarCoding 分布接口](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/Formal/MAISPlanarCoding.lean#L82) · [MAISO45 入口](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/Formal/MAISO45.lean#L1)

## 三、O5 中的坐标和面子空间

### coordinate 与 coord

MAISSelectionEnergy.lean:24 的 private coordinate 和 MAISSelectionRadialFlow.lean:15 的 private coord 类型都是 (I → G → ℝ) →L[ℝ] ℝ。两者定义体同为 ℝ 上先取索引 i 再取 a 的两个 ContinuousLinearMap.proj 的复合。Energy 还在 :27–35 为 Params 的三个块定义 firstWeight、secondWeight、outputWeight。RadialFlow.hasDerivAt_normSq 在 :34–47 手动重写这三个相同复合。Energy 的实际调用是 euclideanCovector、euclideanCovector_apply_self 和 hasDerivAt_gate。RadialFlow 的调用集中在范数平方的逐坐标求导。

最低风险的共用位置在 Energy 当前所在层。RadialFlow 已经 import Energy，只需使用同一套三个权重坐标映射并保留化简应用引理。无需另外引入一个只包装两条投影的模块，也不应反向 import RadialFlow。两个名称与数据概率的 coordinateLaw 无关。 [Energy 坐标定义](https://github.com/nuodeng33/open-math-lean-studies/blob/484f198eb09c8480c90545b23927b538afa51e73/NeuralNetworkResearch/Formal/MAISSelectionEnergy.lean#L24) · [RadialFlow 逐坐标导数](https://github.com/nuodeng33/open-math-lean-studies/blob/484f198eb09c8480c90545b23927b538afa51e73/NeuralNetworkResearch/Formal/MAISSelectionRadialFlow.lean#L15)

FaceOperator 已直接 import Energy、FaceTaylor、RadialFlow。交叉检查 RadialFlow 的八个公开声明后，FaceOperator 对其唯一显式用途是 parameterTables_metric :241 调用 SelectionRadialFlow.dot_coordinates。它展开的恰好是 Energy 定义的 euclideanCovector。可把这条底层等式的证明下移至 Energy，在旧命名空间保留兼容转发；然后尝试删去 FaceOperator → RadialFlow 的边。NormalizedFlow 实际调用 RadialFlow.hasDerivAt_normSq 和径向引理，仍需保留相应依赖。 [FaceOperator 的坐标度量](https://github.com/nuodeng33/open-math-lean-studies/blob/484f198eb09c8480c90545b23927b538afa51e73/NeuralNetworkResearch/Formal/MAISSelectionFaceOperator.lean#L239) · [NormalizedFlow](https://github.com/nuodeng33/open-math-lean-studies/blob/484f198eb09c8480c90545b23927b538afa51e73/NeuralNetworkResearch/Formal/MAISSelectionNormalizedFlow.lean#L18)

### tiedPlane 与 maskPlane

FaceOperator.ParameterSpace 是 EuclideanSpace ℝ (I × Fin 3 × G)，parameterTables 和 packParameters 把它同 Params 的三个表来回转换。FaceOperator.tiedPlane :252 在固定实际参数 p 下取满足 Tangent p (parameterTables x) 的 x。UniformFace.maskPlane :30 取满足 MaskTangent m (parameterTables x) 的 x，m 可以是任意有限布尔掩码。其 tiedMask p 捕获 p 的零门条件。maskTangent_iff :26 和 maskPlane_eq_tiedPlane :55 已证明实际参数特例与一般构造相连。两处 Submodule 的加法、数乘闭包，以及 inclusion、coordinates、metric 都重复使用 parameterTables 和相同门线性方程。

建议以 maskPlane 作为唯一一般构造。可在 FaceOperator 的坐标层先放下共享的 maskTangent、tiedMask 和子空间相关定义，或将纯坐标和零门子空间放进被 FaceOperator 与 UniformFace 双方导入的基础层。随后定义 tiedPlane p 为 maskPlane (tiedMask p)，复用 inclusion、coordinates 和度量事实，在旧命名空间维持公开签名。UniformFace 已导入 FaceOperator，不能把原 FaceOperator 改为导入 UniformFace。Graph 中 UniformFace :97、:127–144 和 AngularVelocity :97、:112–150 确实需要任意面掩码及相应子类型；FaceOperator.actual_face_velocity :297–314 则是依实际点 p 表述的公开定理，且由 O5KernelCheckpoint :55 审核。务必保持 FaceIndex 的第一分量是活跃门掩码、第二分量是零门约束掩码。 [点的 tiedPlane](https://github.com/nuodeng33/open-math-lean-studies/blob/484f198eb09c8480c90545b23927b538afa51e73/NeuralNetworkResearch/Formal/MAISSelectionFaceOperator.lean#L252) · [有限 maskPlane 与桥接](https://github.com/nuodeng33/open-math-lean-studies/blob/484f198eb09c8480c90545b23927b538afa51e73/NeuralNetworkResearch/Formal/MAISSelectionUniformFace.lean#L17) · [实际角速度调用](https://github.com/nuodeng33/open-math-lean-studies/blob/484f198eb09c8480c90545b23927b538afa51e73/NeuralNetworkResearch/Formal/MAISSelectionAngularVelocity.lean#L97)

## 四、O48 特例和通用模型

MAIS.Alignment.Parameters 是 Fin 7 → ℝ。编码是 p0*x+p1*y+p2 后接 ReLU，两个输出以 p3/p4 乘隐藏态、加 p5/p6 后再接 ReLU。其人口损失以 pairExpectation 积分两坐标误差。MAIS.AlignmentFrontier.Parameters m k 是具名结构，含 encoder、hiddenBias、decoder、outputBias 四块，隐藏层和输出层也各用 ReLU，求和及输入人口损失一般化到 Fin m。令 m=2、k=1，按上述索引解包，预测逐点相同。应保留所有七个自由方向，尤其隐藏偏置和两个独立解码系数。 [O48(2) 七维参数](https://github.com/nuodeng33/open-math-lean-studies/blob/484f198eb09c8480c90545b23927b538afa51e73/NeuralNetworkResearch/Formal/MAISAlignment.lean#L19) · [O48(1) 一般参数](https://github.com/nuodeng33/open-math-lean-studies/blob/484f198eb09c8480c90545b23927b538afa51e73/NeuralNetworkResearch/Formal/MAISAlignmentFrontier.lean#L175)

O48(2) 的现有定理在 Fin 7 → ℝ 的标准拓扑上证明实际 IsLocalMin。两个命名见证的风险均为 5/24，alignment 分别为 1 和 1/2。对已有正式发布接口，建议保留这一陈述，先加具体的解包/反包互逆、逐点重构一致、区间/有限积损失一致以及 alignment 一致。在 s∈[0,1] 下积分等式可由现有 pair mixture 复用。若要把局部极小值写到一般结构上，还需要给该结构采用合适的有限乘积拓扑并证明参数编码是同胚，才能传递所有邻域。只把见证塞入某个子空间不够。当前 Lean import 图中没有模块 import MAISAlignment，已知公开调用在固定 A4 论文和检查文档，兼容层的行为验证成本较小。 [两个局部极小值的精确陈述](https://github.com/nuodeng33/open-math-lean-studies/blob/484f198eb09c8480c90545b23927b538afa51e73/NeuralNetworkResearch/Formal/MAISAlignment.lean#L145)

O49 和 O51 在这里研究线性隐藏态、tied 解码与输出 ReLU 的网络。O51 的隐藏态可取负值，目标还有第二行重要性与交叉罚项。它们能共享疏均匀分布、矩与 ReLU 初等事实。O48 的一般模型在隐藏层额外激活且解码自由，不能直接用 O48 通用参数结构替代 O51 的原始目标。O5 的 Params 又是有限群乘法表上的三个权重块，有独立的梯度流与概率语义。 [O49 三列存储模型](https://github.com/nuodeng33/open-math-lean-studies/blob/484f198eb09c8480c90545b23927b538afa51e73/NeuralNetworkResearch/Formal/MAISExtraStorage.lean#L116) · [O51 原始目标](https://github.com/nuodeng33/open-math-lean-studies/blob/19f05330e6cc64c0976f92f09a120d40a0387752/NeuralNetworkResearch/Formal/MAISPhaseSymmetry.lean#L74) · [O5 参数类型](https://github.com/nuodeng33/open-math-lean-studies/blob/484f198eb09c8480c90545b23927b538afa51e73/NeuralNetworkResearch/Formal/MAISSelectionRadial.lean#L22)

## 五、按依赖安排后续改动

1. 先在展开源码共用 sparse-uniform 法则、支撑与四分量积分，保留旧命名包装。新依赖应落在分布层。检查原本只为 coordinateLaw 引入 AlignmentFrontier 的调用能否变薄。
2. 把 Lake 配置整理与数学证明移动保持为可分别核对的小变化。确认默认构建覆盖表中各模块，并运行独立 O5 检查点。在报告中记录运行的提交或工作树状态。
3. O5 先消除 Energy/RadialFlow 的投影复写，再改 FaceOperator/UniformFace 子空间。前者可沿已有依赖实施，后者需要保留公开桥接和检查点。归并后重点验证 FaceOperator、UniformFace、AngularVelocity、NormalizedFlow 与 O5KernelCheckpoint。
4. O48 先补 Fin 7 特例与一般结构的等式桥接。将局部最优完全搬至一般结构需要拓扑工作，目前没有下游所需的证明缺口。保持它和 O51 共享概率的迁移独立。
5. 指定开发集成的起点再搬提交。19f0533 已含 6d21d76 的证据祖先，484f198 含独立推进的 O4 论证，main 管理固定的发布载体。仅比较末端同名文件容易把不同证明状态混到一次发布上。

## 附录、固定快照的完整项目内直接导入

下表给出 19f0533 的实读图。带 MAISSelection 前缀的名字在表中省略前缀。删掉 MAISO45 和 MAISO51Global 两行即得到 484f198 与 6d21d76，两者其余模块与边完全相同。main 的三个 ZIP 子图分别由第一节成员表和 O5KernelCheckpoint 的传递闭包给出。

| 模块 | 直接导入的项目模块 |
| --- | --- |
| `MAISAlignment` | `MAISClipping` |
| `MAISAlignmentFrontier` | `MAISTiltedPair` |
| `MAISClipping` | 无 |
| `MAISCoherence` | 无 |
| `MAISCosetSelection` | `MAISDecay` |
| `MAISDecay` | 无 |
| `MAISDecayObjective` | `MAISDecay` |
| `MAISExtraStorage` | `MAISAlignmentFrontier` |
| `MAISO45` | `MAISPlanarCoding` |
| `MAISO51Global` | `MAISPhaseSymmetry`, `MAISO51LocalBoundary` |
| `MAISO51LocalBoundary` | `MAISClipping` |
| `MAISPhaseSymmetry` | `MAISAlignmentFrontier` |
| `MAISPlanarCoding` | 无 |
| `AnalyticEndpoint` | 无 |
| `AngularLength` | `SlowTime` |
| `AngularVelocity` | `UniformFace`, `NormalizedFlow` |
| `BaselineCollapse` | `CriticalLimit`, `Variance` |
| `CriticalLimit` | `Energy` |
| `Cutoff` | `Support` |
| `Endpoint` | 无 |
| `Energy` | `Face`, `RelativeFlow` |
| `ExponentialEnvelope` | `SlowTime`, `NormalizedFlow` |
| `Face` | `Radial` |
| `FaceOperator` | `Energy`, `FaceTaylor`, `RadialFlow` |
| `FaceProjection` | 无 |
| `FaceRayleigh` | `Endpoint`, `RelativeFlow` |
| `FaceTaylor` | `TaylorRemainder` |
| `FiniteDescent` | 无 |
| `GaussianSupport` | `Law` |
| `Law` | `Endpoint` |
| `NonzeroLimit` | `Radial`, `Support`, `Endpoint` |
| `NormalizedFlow` | `RadialFlow`, `SlowTime` |
| `Radial` | `MAISDecayObjective` |
| `RadialFlow` | `Energy`, `Variance` |
| `RatioTrap` | `SlowTime` |
| `RelativeFlow` | 无 |
| `ScaleGap` | `NormalizedFlow` |
| `SlowDissipation` | `SlowTime` |
| `SlowTime` | `RelativeFlow` |
| `Support` | `MAISDecay` |
| `TaylorRemainder` | `Radial` |
| `UniformFace` | `FaceOperator`, `NonzeroLimit` |
| `Variance` | `Radial` |
| `MAISSingleNeuronSpectrum` | 无 |
| `MAISTiltedPair` | `MAISClipping` |
| `O5KernelCheckpoint` | `AngularVelocity`, `BaselineCollapse`, `CriticalLimit`, `ExponentialEnvelope`, `FaceOperator`, `FaceRayleigh`, `NormalizedFlow`, `RatioTrap`, `ScaleGap`, `UniformFace`, `AnalyticEndpoint`, `AngularLength`, `Energy`, `FaceProjection`, `FaceTaylor`, `GaussianSupport`, `RadialFlow`, `TaylorRemainder`, `Cutoff`, `Face`, `FiniteDescent`, `Law`, `NonzeroLimit`, `RelativeFlow`, `SlowTime`, `SlowDissipation`, `Variance` |

计算依据为固定提交上的 git ls-tree -r、git grep -n '^import '、git show REV:PATH、git merge-base 和 ZIP 内存解析。Lean 源码重用以 Git blob 哈希检查。表中边不含 Mathlib；没有据此断言可以删除任意一条传递冗余 import，因为编译还需要模块带来的实例、记法和显式调用。

## 重构后的逐模块导入表

以下由开发工作树中的 [audit_imports.py](../Formal/audit_imports.py) 生成。上一张表对应固定提交。Lake 库配置只控制构建入口，Lean 模块保留原来的文件名和导入名。

46 files, 5 libraries, 75 direct local imports.

The arrows point from a module to its direct local imports.

| Module | Lake library | Direct imports | Local transitive imports |
| --- | --- | --- | ---: |
| MAISAlignment | MAISA4 | MAISClipping | 2 |
| MAISAlignmentFrontier | MAISA4 | MAISSparseUniform, MAISTiltedPair | 4 |
| MAISClipping | MAISA4 | MAISReLU | 1 |
| MAISCoherence | MAISA4 | — | 0 |
| MAISCosetSelection | MAISA5 | MAISDecay | 1 |
| MAISDecay | MAISA5 | — | 0 |
| MAISDecayObjective | MAISA5 | MAISDecay | 1 |
| MAISExtraStorage | MAISA4 | MAISClipping, MAISSparseUniform | 3 |
| MAISO51LocalBoundary | MAISA4 | MAISClipping | 2 |
| MAISPhaseSymmetry | MAISA4 | MAISReLU, MAISSparseUniform | 2 |
| MAISPlanarCoding | MAISA4 | — | 0 |
| MAISReLU | MAISModels | — | 0 |
| MAISSelectionAnalyticEndpoint | MAISO5 | — | 0 |
| MAISSelectionAngularLength | MAISO5 | MAISSelectionSlowTime | 2 |
| MAISSelectionAngularVelocity | MAISO5 | MAISSelectionNormalizedFlow, MAISSelectionUniformFace | 17 |
| MAISSelectionBaselineCollapse | MAISO5 | MAISSelectionCriticalLimit, MAISSelectionVariance | 8 |
| MAISSelectionCriticalLimit | MAISO5 | MAISSelectionEnergy | 6 |
| MAISSelectionCutoff | MAISO5 | MAISSelectionSupport | 2 |
| MAISSelectionEndpoint | MAISO5 | — | 0 |
| MAISSelectionEnergy | MAISO5 | MAISSelectionFace, MAISSelectionRelativeFlow | 5 |
| MAISSelectionExponentialEnvelope | MAISO5 | MAISSelectionNormalizedFlow, MAISSelectionSlowTime | 10 |
| MAISSelectionFace | MAISO5 | MAISSelectionRadial | 3 |
| MAISSelectionFaceOperator | MAISO5 | MAISSelectionEnergy, MAISSelectionFaceTaylor | 8 |
| MAISSelectionFaceProjection | MAISO5 | — | 0 |
| MAISSelectionFaceRayleigh | MAISO5 | MAISSelectionEndpoint, MAISSelectionRelativeFlow | 2 |
| MAISSelectionFaceTaylor | MAISO5 | MAISSelectionTaylorRemainder | 4 |
| MAISSelectionFiniteDescent | MAISO5 | — | 0 |
| MAISSelectionGaussianSupport | MAISO5 | MAISSelectionLaw | 2 |
| MAISSelectionLaw | MAISO5 | MAISSelectionEndpoint | 1 |
| MAISSelectionNonzeroLimit | MAISO5 | MAISSelectionEndpoint, MAISSelectionRadial, MAISSelectionSupport | 5 |
| MAISSelectionNormalizedFlow | MAISO5 | MAISSelectionRadialFlow, MAISSelectionSlowTime | 9 |
| MAISSelectionRadial | MAISO5 | MAISDecayObjective | 2 |
| MAISSelectionRadialFlow | MAISO5 | MAISSelectionEnergy, MAISSelectionVariance | 7 |
| MAISSelectionRatioTrap | MAISO5 | MAISSelectionSlowTime | 2 |
| MAISSelectionRelativeFlow | MAISO5 | — | 0 |
| MAISSelectionScaleGap | MAISO5 | MAISSelectionNormalizedFlow | 10 |
| MAISSelectionSlowDissipation | MAISO5 | MAISSelectionSlowTime | 2 |
| MAISSelectionSlowTime | MAISO5 | MAISSelectionRelativeFlow | 1 |
| MAISSelectionSupport | MAISO5 | MAISDecay | 1 |
| MAISSelectionTaylorRemainder | MAISO5 | MAISSelectionRadial | 3 |
| MAISSelectionUniformFace | MAISO5 | MAISSelectionFaceOperator, MAISSelectionNonzeroLimit | 12 |
| MAISSelectionVariance | MAISO5 | MAISSelectionRadial | 3 |
| MAISSingleNeuronSpectrum | MAISO92 | — | 0 |
| MAISSparseUniform | MAISModels | — | 0 |
| MAISTiltedPair | MAISA4 | MAISClipping | 2 |
| O5KernelCheckpoint | Explicit replay | MAISSelectionAnalyticEndpoint, MAISSelectionAngularLength, MAISSelectionAngularVelocity, MAISSelectionBaselineCollapse, MAISSelectionCriticalLimit, MAISSelectionCutoff, MAISSelectionEnergy, MAISSelectionExponentialEnvelope, MAISSelectionFace, MAISSelectionFaceOperator, MAISSelectionFaceProjection, MAISSelectionFaceRayleigh, MAISSelectionFaceTaylor, MAISSelectionFiniteDescent, MAISSelectionGaussianSupport, MAISSelectionLaw, MAISSelectionNonzeroLimit, MAISSelectionNormalizedFlow, MAISSelectionRadialFlow, MAISSelectionRatioTrap, MAISSelectionRelativeFlow, MAISSelectionScaleGap, MAISSelectionSlowDissipation, MAISSelectionSlowTime, MAISSelectionTaylorRemainder, MAISSelectionUniformFace, MAISSelectionVariance | 32 |
