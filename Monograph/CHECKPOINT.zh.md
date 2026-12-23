# MF-25 专著续作检查点 · 2026-12-23

## 开工与防冲突

Windows 专用工作树 E:\mf25-monograph-4371，分支 codex/mf25-monograph-4371，从 ef46547192ec4ab98e44eccaa0b099f2951e1455 创建。先查 git status / log，勿覆盖其他代理变更。研究分支单独工作树，只读 Git 对象。用户已明确持续授权仅向 origin 的 refs/heads/codex/mf25-monograph-4371 推送。指定单个普通快进 refspec，禁强推、禁创建 PR、禁写其他分支。原始任务见 [任务要求](TASK.zh.md)。交接压缩包仍缺，未检的候选不记分。

WSL Ubuntu 用户 nuodeng，~/mf25-4371/Lean 是专用编译副本。以 Windows 专用 Git 树为准，核对差异后将改动的源码同步到 WSL。勿覆盖 .lake/packages。第一轮另从空的项目输出目录重建，环境见 [实测记录](FORMALIZATION_STATUS.md)。灾备在 E:\mf25-lean-backups，使用 git bundle verify 验证本地包。Windows 自带 py 启动器的登记路径失效，可以用 Codex primary runtime dependencies 下 python/python.exe 或 WSL python3。

当前范围为十章已有成果全部端到端形式化。第 2 至 4 章从 34b037be 分出独立本地工作树 codex/mf25-abc-4371，按[ABC 交接](ABC_NEXT.zh.md)核对。此处继续公共基础、第 5 至 10 章和总验收。已完成 [OrderedB](OrderedB/README.zh.md) 全 19 模块严格编译、1,038 项常量公理核对、241 个具名证明和逐项重放。只在证明原有序复度为奇且核对通过后，按用户要求在 GitHub 通知研究方并核对接收。不得从单端计数触发。[335 组跨特征推移](ABC/ReviewB/TRANSFER.zh.md)及[两次反射经典复核](ABC/ReviewB/README.zh.md) 支持修订后有序复次数为偶数。端到端 Lean 质量分解与独立交换铅笔均未完成。未触发奇数通知。

原有暂缓安排已解除。按[接续表](INTEGRATION.zh.md)追踪跨章定理。六、七、八门精确值和未决猜想只列现有证据。各轮下方的工作状态以记录当时为准。

## 当前成果与下一个引理

第七章端到端验收完成，见[原文、定理与重建入口](../StructureCompetition/Lean/Audit/CHAPTER7.zh.md)。任意闭半代数目标的三种同伦、显式次数界、距离判据、精确覆盖数和附带例子均已接通。283 个模块独立严格重建并重放，全部源摘要与正式树相符。第十章只保留[已有交接](../StructureCompetition/Handoff/Chapter10/README.zh.md)，本轮到第七章为止。

第二十五轮收录[第七章适当表示](../StructureCompetition/Lean/Audit/PROPER_REALIZATION.zh.md)。从原始半代数图及连续性得到内在竞态目标上的两种同步最小值和三种同伦等价。当前主工程 1,538 个模块，8,297 项公理打印，20,164 个常量。全章独立重建与任意闭目标的补充正在另验。[第十章交接目录](../StructureCompetition/Handoff/Chapter10/README.zh.md) 在正式构建根之外，共享 249 份带重放记录的源码和依赖。暂停第十章的本地推进。

收尾时的正式主工程以第二十四轮的 1,368 个模块为准。第五章十门阈值与最小样本、加权激活均已入库。第六章另核完 [SOLID-44 的 15,039 行](RESEARCH_DELTA.zh.md#44-次纯幂的五个面)。主工程下一轮、七门 33 至 40 次及 42 次、八门 55 次的完整重建和重放尚未验收。恢复工作先核对各包源码和已验证对象，不能把中断的验证记录计入通过范围。

第六章的 [56 次系数证书](Audit/EightFlags/README.zh.md) 已独立复算 32 个 57 阶可逆子式。核对了 21 个水平候选和 11 个变斜率候选在给定点的区别。待接 Lean 的部分包括一般参数下的最高项抵消、非退化开像、排除其余历史及其闭包的作用。七门与八门的实稠密精确值仍保留。

第五章 [最小样本](MinimumSample/README.zh.md) 把随取值变化的短区间界转成独立和的最大点质量。[桶激活](WeightedActivation/README.zh.md) 把逐点指数惩罚转成覆盖格数的指数期望。两包均通过四关。下游还要估计该期望，并对实际傅里叶积验证前提。

本轮登记至研究提交 9cb44924 的[增量原稿](RESEARCH_DELTA.zh.md)和[两组有限域图](Audit/PairCharts45/README.zh.md)。在幂零商环独立复核 17 个 39 元点及三个核方向，矩阵候选可从 2,943 字节种子直接生成。下一步将一阶矩阵和三个核方向上的二次项接入实际图的 Lean 计算，并核对实特化。尚无同一连通分量上的异号点证书。

第五章 [FrequencyPacking](FrequencyPacking/README.zh.md)、[DiscreteFourier](DiscreteFourier/README.zh.md)、[FourierSharing](FourierSharing/README.zh.md) 已通过四关。下一步是把最小抽样、桶激活和加权集中的原子上界接入同一分布，当前 `reduce` 明确保留点质量假设。

第五章 [KhanSieve](KhanSieve/README.zh.md) 的十至十三门有限筛与十四门起的上游结论已合并，四关通过。对每个 $m\ge10$ 同时有 $d(m)\le D(m)<m(m-1)$。未决的小预算精确值继续留空。后续重点是从真实程序接通第二项所需的窗口和原子估计。

第五章和集见证、末端试验与单源抽样树已通过四关。[TerminalTree.obstruction](TerminalTree/Main.lean) 保留来源、可用门、原子质量及预算等假设。下一步用实际频率样本和切口证明这些假设可同时满足。

第五章 [普通门费用的稳定性](CostTransport/README.zh.md) 和[切口间的候选门数](CostWindows/README.zh.md) 连同两个上游包已通过四关。真实程序的旧枢轴、实际费用下界和时间次序均保留。下一步将窗口估计接至具体切口与可延伸的见证，不能将单个窗口的充分条件直接替代第二项。

主工程第二十四轮 1,368 模块、7,775 个公理打印目标完成重放。第九章二元型至 297 源、角度至 62 源。第十章铅笔至 349 源、孤立缺口至 118 源。冻结的源码树中 Lean 目录归档 SHA-256 为 `aa7039ec631bdce7caa7ed5263baf6e5511a1376604b708df92b12530b635482`。下一轮包含 45 维三包，中心表的实际见证和真实权重一致有界需分别核对。

第五章 [输入的射影坐标](ProjectiveSections/README.zh.md)、[局部枢轴费用](LocalFlags/README.zh.md)和[固定当前记录的完整延伸](RecordedFlags/README.zh.md)均通过四关。每一个特殊输入对都要能保留先前指定的记录并延伸下去。后续接入多步总费用时，不能把取自不同估值的选择当成同一个见证。

第五章 [任意分布的阻碍](DiffuseObstruction/README.zh.md) 与[原始前缀上的位移分散](RawDispersion/README.zh.md) 均已通过四关。分别记录给定实权分布的反证与原程序分布的构造。

第五章 [SharpLimits](SharpLimits/README.zh.md) 四关通过。对真实输出与代数边界，$m^2$ 减去边界所得的差均等价于 $m^2/\log_2m$。所有中间次数及抵消都允许。更细的余量需继续按后续包核对。

第五章 [Pools](Pools/README.zh.md) 完成四关。有限样本的父索引允许重复，下一层可依赖完整已实现的历史。同一批终点既能留下足够多高枢轴，又能避开端点全异的等差匹配，与原始切口费用界矛盾。这里保留数值条件，渐近参数的同时可行性在 SharpLimits 核对。

第五章 [Packing](Packing/README.zh.md) 四关通过。原始前缀上的独立和满足幂次分散界，任意可达切口在费用不等式下必须出现多对等差。随机池耦合和两条次数边界的首项极限单列。主工程第二十四轮已固定第九章二元型 297 源和角度 62 源、第十章铅笔 349 源和孤立缺口 118 源，在独立目录做全量验证。

第二十三轮主工程 1,136 模块。第 9 章 [二元型](../StructureCompetition/Lean/Audit/BINARY_FORMS.zh.md) 至 283 源，独立审查覆盖余维一篇中的对数下界，定量分类另完成高频与低频排除。第 10 章 [铅笔选择](../StructureCompetition/Lean/Audit/PENCIL_ONE.zh.md) 至 270 源，给出所有中心目标的一个实际乘积方向。[孤立缺口](../StructureCompetition/Lean/Audit/ISOLATED_GAPS.zh.md) 至 43 源，规范切片与按指定次数添积通过四关，另证放宽的任意两步延长之闭包为零测集。后续恢复仿射系数和精确折叠约束，不能用比较模型的误差决定 MF-25。

第 5 章 [Specialization](Specialization/README.zh.md) 已过四关。任意可达前缀上的二阶段选择、任意后续前缀的延伸和切口约束共用同一条程序的费用。完整抽样和首项极限仍按后续包核对。[增量索引](RESEARCH_DELTA.zh.md) 只读跟踪到 b3cd8abe，重跑 23 项算术检查。

第二十二轮合并 979 个本项目模块。第 10 章 [平移矩阵](../StructureCompetition/Lean/Audit/TRANSLATED_MATRICES.zh.md) 完成四关，有限和与有限测度版均已覆盖。铅笔至 236 源，七门真实同次输出与双标记主图的闭包差异落在闭零测例外内，`full_penalty` 已无额外例外覆盖假设，仍未判定误差是否为零。[比较模型](../StructureCompetition/Lean/Audit/ISOLATED_GAPS.zh.md) 首批验证到式 (3)。第 9 章二元型至 199 源，余维一篇的独立平方根下界通过。下一批继续对数增强、铅笔定量比较及比较模型的真实乘法延长。

第 5 章 [自适应移位](ShiftProfiles/README.zh.md) 的归一化缺口下极限已加强到 $1/2$，适用于没有另加中间次数限制的原问题。以 [Variations](Variations/README.zh.md) 的总费用、任意子集能量和切口约束为起点。独立数学复核与盲审均通过。后续全首项需要更强的抽样论证。

第 5 章 [Variations](Variations/README.zh.md) 的任意门子集能量和不限制中间次数的缺口量级已过四关。对实边界、代数边界以及夹在二者之间的任意序列，都有 $m^2-a(m)=\Theta(m^2/\log_2 m)$。首项系数与第二项要用更强估计，不能直接引用受限模型。

第三章独立交换路线已登记 [零端和原端的复核范围](ABC/ExchangeB/README.zh.md)。两族 1971 和一族 112 均为局部计数，原端 11870 仅为简单点下界。十个算术入口通过。未穷尽的固定点与逃逸仍影响总奇偶。研究稿[第十三次增量](RESEARCH_DELTA.zh.md)至 3722ed15，十六次算术复算与记录一致。

第二十一轮 chap21-lean.tar 的 SHA-256 为 a6b45a0edfa2bdb1504330949e3f898b12d4460f041e1de3a9d76e8a8ac12932。主工程 869 个模块、5,256 项公理打印、12,965 个本地声明与 869 项重放通过。半代数几何到 Minima，07-C、07-G、07-M 均已过四关。第九章到 RealWeights，第十章到 PenaltyIdentity。后续接 TranslatedMatrices、IsolatedGaps、余维一后段与双读出式 (9)。

第二十轮 chap20-lean.tar SHA-256 为 d74961a95683d54a2296c3332bca5c98ed6600265f858d75e27e73cd0c83f083。主工程 757 个模块、4,732 条显式公理打印、11,919 个本地常量与 757 项导入重放通过。二元型到 FixedEnergy，铅笔到 FiniteCover 和 GenuineGuard，二阶矩与实投影到 SmallDefect 及 Growth，第七章半代数几何到 Strips。下一批接一般参数分量、Glaeser 稳定、表示极小值、双标记距离与余维一分类。

第五章 [十四门起的上界](KhanBounds/README.zh.md) 通过四关，第三步 (4,3,2) 只需费用 5。10–13 门的特殊节省与整数筛另证。[切口秩](CutRanks/README.zh.md) 已严格重放 107+21 模块，后续无上限反向界接多尺度变分和自适应剖面。

第十九轮 chap19-lean.tar 的 SHA-256 为 88da057959a2bad48e139dee1d1e764b165471f5f5d03d565cd6a8c6c0646123。616 模块、4,029 项公理打印和 10,376 个本地常量均检查通过，含逐模块重放。二元型到 Classification，铅笔到 FiniteCover，二阶矩到 Power，有限实投影到 Coordinates。下一步合并第九章平衡轨道及数组度量，铅笔对障碍，二阶矩的半代数增长与加权反例。第七章利用完整导数符号区间补第八章共用的分量与稠密性。

[第五章反向界](ReverseBounds/README.zh.md) 的 78 个上游和 32 个本包模块已严格复验。若实际乘积次数全都至多为目标上限，三种边界的两项展开和分母余项上极限 7/2 已通过四关。原始模型下 `necessary_tail` 只给高次枢轴的必要条件。后续接 KhanBounds、CutRanks 和带任意升次的反向界。

第一章 [30 个原始入口](Original32/README.zh.md) 的 157 个历史模块已经一一接入并核对。`Original32` 两个真实电路连接通过四关。收缩模型的缺口不能用来判定 d(6)。下一步沿历史清单单独核对原稿的定义等价与量化结论，不重复 Taylor32 计算。

第十八轮 chapter10e-lean.tar 的 SHA-256 为 181e86848e974abcc6c39612762c0b1c4c752462edf41b65e29ea564e9506825。主工程 526 个模块、3,571 项打印和 9,390 个本地常量及全部 526 项导入重放通过。第九章到 BinaryForms.CubicExclude，第十章到 PencilSelection.ParallelEscape、MomentComparison.Distance。下轮接二元型分类、多项式铅笔解析规则、(9)–(10) 与实半代数投影。

第十七轮 chapter10d-lean.tar 的 SHA-256 为 cc6d077dc76a62119374fcccdcfb14c754d70eef88999b1ca9490840d065e549。主工程 454 模块、3,144 项显式公理、8,668 个本地常量及 454 项重放均通过。第九章到 BinaryMode.SharpStability 与 BinaryForms.Determinant，第十章到 PencilSelection.AllDirections 和 MomentComparison.Nuclear。下一批汇合二元型的临界根、解析选取及比较映射。

第一章 [Generic32](Audit/GENERIC32_BLIND.zh.md) 和第五章 [TaperedConstruction](Audit/TAPERED_CONSTRUCTION_BLIND.zh.md) 已独立复建并重放。指定研究版本的三行 32 次覆盖证书复跑在[第十二次增量](RESEARCH_DELTA.zh.md)另列。可在仓库根运行 `python3 -IB Monograph/verify_snapshot.py` 对照 Git 源文件和各个包的机器记录。

[第五章递减宽度构造](TaperedConstruction/README.zh.md) 的 44 模块及 35 个上游已完成两次清洁重放，给出精确覆盖、常数 48 的前向界和实边界、代数边界的共同首项。反向从次数有界模型到无界中间次数的过渡须单独核对。

第十六轮 chapter10c-lean.tar 的 SHA-256 为 070eae17578bd2cd66dc76b3c619d84b20f5f47cc09f89a338369fd81ccc013d。主工程 392 模块、2,728 项公理打印和 7,671 项本地声明及 392 项重放通过。[10-X](../StructureCompetition/Lean/Audit/THREE_SHARED.zh.md) 的任意预算结论已过四关，第三关独立核对实际乘积消元，第四关独立复建和重放 83 个模块。第九章已到 CubeWitness，第十章铅笔到 Sixth。下一批接双实输入稳定性、一般射影方向与两锥的二阶矩比较。

第十五轮 chapter10b-lean.tar 的 SHA-256 为 8bbe109699accdff6c39b6efc164c966efec36e172517168cb3b0576d244bd86。主工程 350 模块、2,425 项打印和 6,837 项本地声明及 350 项重放通过。第九章已到 CubicDescent，第十章到 PencilSelection.Sequence 和 ThreeShared.Individual。

第一章 [RealDegrees](RealDegrees/README.zh.md) 已对 5 门 15–17、6 门 21–28 共 11 组精确目标完成严格编译和导入重放。[逐次数汇总](Spectra/README.zh.md) 已从新目录复建重放 26 个依赖和本包 7 模块，并通过独立数学审查和盲审。[Generic32](Generic32/README.zh.md) 已通过 24 模块和 1,929 项逐常量检查及重放，覆盖共同开集、五重根切片、两条实分支和实因子下降，保留全部非零条件。[五系数、域交换和 product24 双支](Wires32/README.zh.md) 已通过四关。旧库乘法预算的 30 个入口对应 157 份原件，接着联合导入，核验两类参数和实际原始程序之间的连接。

第十四轮 chapter10a-lean.tar 的 SHA-256 为 b61b9af46aecbc492e372772a7042ca8f6ef3804bac4c052e5dfd794b29790a0。主工程 297 模块、2,048 项公理打印、6,032 个本地常量及 297 项重放全部通过。[共享读出](../StructureCompetition/Lean/Audit/SHARED_READOUT_LIMIT.zh.md) 已到 Norms，[双实输入](../StructureCompetition/Lean/Audit/BINARY_MODE.zh.md) 首批止于 Completion、LargeOutput、Nearest。下一批审查其余局部至全局、奇方共轭及定量部分。第五章 [BudgetAsymptotics](BudgetAsymptotics/README.zh.md) 的 28 个模块和 1 个上游已复算通过，含长度三阶下界和真实矩形分块。TaperedConstruction 另在接具体门和整数排布。第十章 THREE-SHARED §§1、5 的逐目标与共享上界采用新恒等式，后续以保留全系数的投影极限证明共享下界。[第八章根式判号](../StructureCompetition/Lean/Audit/DYADIC_BLIND.zh.md) 已独立重放 95 个模块。

1. [P2 分项状态](../StructureCompetition/Lean/Audit/STATUS_SYMMETRIC.md)。有效模型三个预算段的主要结论、实际分量闭像、最少策略数、Schatten 与算子范数、全范数严格差距、可缩性、私有开邻域和唯一典型成本已通过本轮机验。[独立审查](../StructureCompetition/Lean/Audit/REVIEW_EFFECTIVE_1_TO_N.zh.md) 仅复现到 ComponentErrors。完整复核见 [主结果盲审](../StructureCompetition/Lean/Audit/P2_BLIND_FINAL.zh.md)。逐文件结果见 lean-audit.json。
2. 已证明 08-P2-M1、M2，Support、SpectralPadding、SupportLift、StableMenus 分别负责支集压缩、零点一致小谱分解、任意位置递归局部提升、可缩及菜单误差。原始参数在 m<n 和方阵时的双向分类、定向分量、任意 m≥n 的满闭像分量，以及标记线投影的适当商和 m<n 的误差衔接均已机验。
3. P2 主结果完成原稿语义、内核、独立数学审查和独立盲审，已从主入口导出。盲审直接针对 bd25ca5e，其余增量边界见主题记录。P3 §5 分块已真实接入球面与球误差，见 STATUS_BLOCKS。P3 §2 极大闭像、§3 系数邻域统一下界与 §5 分块主结论均有[独立复现](../StructureCompetition/Lean/Audit/P3_BLIND_FINAL.zh.md)。p3coeff-lean.tar 对应 95 个模块、785 项打印和完整项目内重放。P3 其余缺口按盲审列项追踪。第七轮 cubic1b-lean.tar 覆盖 116 模块、929 项显式公理、2,990 个本地常量。全线、立方和三次切分的阈值与单切分距离已机验。第八轮 cubic2-lean.tar 的 SHA-256 为 5b69600379cccd4d356a57ebe7e60fe4c835263d45cb3e341b71be129db83e5c，139 模块、1,077 项打印、3,269 个本地常量及 139 项重放。§2 有限优化、紧集上的扩展值最小性、零高度极限、临界容差穷尽见专题记录，独立复现见 CUBIC_BLIND。第九轮 spacing-lean.tar 对应 164 模块、1,241 个显式目标、3,915 个本地常量。已完成贪心、受限最小化、二分和比较次数，及网格极限分布与反例，详见 ALGORITHM 和 SPACING 记录。第十轮 chapter8b-lean.tar 对应 191 个模块、1,416 个显式目标、4,447 个本地常量，含有理输入精确求解、Bottleneck 和 Profiles。第十一轮 chapter8c-lean.tar 已将 EdgeProblem 的间隙值接回 W，完成固定高度相变、计数分布、有限零误差区与常数极限。第十二轮 [临界相变与分量标签](../StructureCompetition/Lean/Audit/CRITICAL_TRANSITION.zh.md) 和[分块及微分补证](../StructureCompetition/Lean/Audit/MATRIX_SUPPLEMENT.zh.md) 采用 chapter8f-lean.tar，SHA-256 为 8dbc05cb1e2a5c4597ee69a50defdfd18efdea00fdb881739a09dfe8a672b88a。原 8d 中三处网格边类型的隐式转换引起重放开销，改为显式传递存在证据。8f 的 239 模块全部重放通过，显式打印 1,678 项，扫描 5,082 项。固定高度盲审独立重建 137 模块，临界与补证独立重建 173 模块。第十三轮 chapter8g1-lean.tar，SHA-256 为 cc715c5d520f30b8488850466e05e74e6aad8aba6c24d9f3bfaa63b8c1cff778。260 模块、1,839 项打印、5,517 个本地常量及 260 项重放通过。已接入原稿判号算法及第十章共享读出至 Envelope。
4. [历史 ABC](ABC/README.md) 已迁移 4 个历史文件，另有 3 个新模块。不得把修订稿有序 B 偶性登记为无条件结论。[第六章](Lean/LocalConvexity.lean) 仅条件推理。已核对研究线到 bfe7be2166e30c48d77a2bcfe1cf2b30564ff84a，十一次增量见 [独立清单](RESEARCH_DELTA.zh.md)。固定四树索引不随研究线漂移。
5. 审计生成器 verify.py 给 P2 新模块默认使用 StructureCompetition.RankOneAtom，若改命名空间须更新生成器。新模块应导入上一阶段所需文件，再由 StructureCompetition/Symmetric.lean 统一导出。新分支声明也须增补生成器并核对总根导出。不写入研究分支。按 [十章计划](MONOGRAPH_PLAN.md) 在 P2 后继续。不用文件数量估算完成率。
6. Legacy4371 第三批完成原七出口依赖和定量补证。核心 128 模块、4,086 个常量。Connections 18 模块、456 个常量，包含共享 LocalConvexity 原件。真实模型已覆盖 0 至 5 的 d=D，D(6)=32，d(6) 二分。局部凸性条件等价余七门 42、43、45 至 46 与八门 55、57 至 61 的五项几何输入，未证缺口传递。核心第三关范围见 [补审](Audit/FOUNDATIONS_EXTENDED_REFEREE.zh.md)。[Refinements](Refinements/README.zh.md) 已按文稿原数值补完两套 33 维闭立方，12 模块、241 个常量和 95 条具名证明通过，[独立复现已通过](Audit/REFINEMENTS_BLIND.zh.md)。[Minors](Minors/README.zh.md) 已把 48、30、59 接回系数坐标，8 模块、782 项打印和重放通过。[Histories](Histories/README.zh.md) 的逐标签分类 23 模块、[Extensions](Extensions/README.zh.md) 的射线与查询 8 模块、[EvenAnchor](EvenAnchor/README.zh.md) 的原稿 16 阶子式及五乘法程序 8 模块均已通过机验和重放。[HistoryIndex](HistoryIndex/README.zh.md) 给出 89 行，10 模块机验重放，另有 2,414 次实际因子交叉检查。[Taylor32 补证](TaylorProofs/README.zh.md) 的闭盒解、矩阵程序和形式平方根已完成 13 个上游、9 个本包模块的重建重放。[Minors 独立盲审](Audit/MINORS_BLIND.zh.md) 已通过。[34 权重图](Chart34Exact/README.zh.md) 的 53、66、87 三个确定余数和局部覆盖已经核验，[复系数同次稠密性](ComplexChart/README.zh.md) 已重放，并证明四图共享一个主开集。[射线与查询](Audit/EXTENSIONS_BLIND.zh.md) 及 [89 行历史](Audit/HISTORY_INDEX_BLIND.zh.md) 的独立重建已通过。[原实图](Audit/CHART34_EXACT_BLIND.zh.md) 与[四图复系数同次逼近](Audit/COMPLEX_CHART_BLIND.zh.md) 通过第四关。第八章 8b 的 136 模块独立盲审见 GRID_ARITHMETIC_BLIND，8d 和 8e 的整包验收统一由 8f 取代。下一步核对整章公开入口及仍由第七章承担的几何依赖。
