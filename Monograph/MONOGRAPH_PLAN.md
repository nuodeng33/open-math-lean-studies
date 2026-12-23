# MF-25 与高维竞态的形式化路线

本目录跟踪数学原文、可复用代码、检验结论和未证环节。固定输入见 [四树索引](SOURCE_INDEX.md)，R 是研究稿，F 是已接手的 Lean 检查点，S、H 是两个历史版本。R 的日期晚于部分旧稿，不能仅按日期决定哪条数学结论有效。

## 全书范围与分工

十章已有成果全部进入端到端形式化，历史梯队仅供安排工作顺序。公共基础与第 5 至 10 章沿主工程推进。第 2 至 4 章按[ABC 交接](ABC_NEXT.zh.md)独立实施，汇入前重验依赖。保留[有序 B 的奇偶性](OrderedB/README.zh.md)。从原图核对历史漏列与修订稿，另查交换铅笔，直接连接泛型次数与 $d(6)$。若经核验证明原有序复度为奇数，在 GitHub 提醒研究方并核对是否收到。研究分支继续只读。

|梯队|章节|当前焦点|
|---|---|---|
|第一|第 1、8 章|第一章原稿逐项复核与独立重放。第八章矩阵多项式、精确菜单、网格和相变。|
|第二|第 10、9、5 章|按此顺序衔接共享读出、张量与二元型、一般预算。|
|第三|第 7 章|消除一般内在竞争、稳定核心和适当映射定理中的几何前提。|

六、七、八门的已知上下界、等价关系和条件性结果全部纳入。未决精确值和猜想不增加假设，不以局部例证补齐。第八章研究的是矩阵映射。见[跨章节接续及新稿清单](INTEGRATION.zh.md)。研究分支维持只读。

## 续作入口

1. 先核对 [命题台账](THEOREM_LEDGER.md) 对应的具体对象和量词。未拆分的工作按下表和索引回溯。自动抓取的标题和代码声明只作为候选。
2. 依 [依赖图](DEPENDENCY_GRAPH.md) 追踪跨章节接口。P2 主结果已接回实际分量，复核各批引理的覆盖范围与原稿量词。
3. 在 [迁移记录](MIGRATION_STATUS.md) 对照 4.24.0 与 4.37.1，保留旧工程、旧声明和原作者版本。每次更新附新提交、声明和可运行审计。未闭合的链见 [未决项与勘误](OPEN_PROBLEMS.md)。
4. 对成熟的新材料，用本地更新过的研究引用执行 `python Monograph/source_index.py --delta origin/research/mf25-function-field-abc`。逐项比较新增、删除和改名。先在旧提交保留记录，再为实质修改分配新版本。脚本本身不联网、不改引用。更新固定提交后重新生成并比较索引，勿将动态分支名写成历史来源。

## 十章拆分队列

下列缩写均指 Git 树内目录。G 为 R 的 `MultiplicationBudget/general-degree/`，J 为 R 的 `MultiplicationBudget/degree32/function-field-abc/`，C 为 R 的 `StructureCompetition/`，SYN 为 S、H 的 `MultiplicationBudget/degree32/synthesis/`。各行是待审内容，不能由列入队列推断其成立。

|章|原稿起点|先兑现的证明义务|后续覆盖|
|---|---|---|---|
|1 模型|R `MultiplicationBudget/README.md`、`MatrixFormal/MatrixCertificates/`|成本与多项式输出等价，最高中间次数只用自动界，区分三种闭包|30、31、32、Taylor32，主导历史穷尽，三个 Jacobian 证书及其实开像|
|2 A|SYN `a-shift-high.md`、`a-quadric-infinity.md`、R `degree32/a_exchange/`（在 MultiplicationBudget 下）|有序化、交换和实提升，四行驻点与七行方程分离|负根支、简化模型、实结式、低位、极限直线与开带、折叠、无穷远，G `MEAN-PAIR.md` 的 (16,12) 双读出及单侧距离|
|3 B|SYN `b-parity.md`、`current-parity.md`，J `B-GLOBAL-15/`、`reflection-pencil/`，G `B-EXCHANGE.md`、`REFLECTION-RANK.md`|统一目标域、规范化和有序映射后，逐项检查两种变形上的无限远计数|稳定与非稳定组、模素数提升、退化抵消、实纤维、相对与绝对计数、转交度、(20,12) 误差|
|4 C 与 ABC|G `PAIR-CHARTS.md`、`PAIR-B-BOUND.md`、`DROP-FLAG.md`、`DROP-B.md`、`DROP-UNION.md`|第五门 12+12 与 16+8 分开，(24,8) 共同程序、符号和逃逸|第六门重建、商余式、共同目标与标签、Grassmann 闭包、降次旗和球面填充、正交补丛|
|5 一般预算|G `README.md`、`SYNTHESIS.md`、`SECOND-TERM.md`|递推的完备性、Jacobian 判据与真实构造分开证明|历史和调度、`KHAN-SIEVE.md`、`ROBUST-GROWTH.md`、`ENERGY.md`、`GENERAL-TAPERED.md`、`SEGMENT-TRANSFER.md`、`LOCAL-RIGIDITY.md`、第三项上下界与额外成本|
|6 六至八门|G `TYPICAL-COST.md`、`WORST-ERROR.md`、`WORST-CONTACT.md`、`EIGHT-FLAGS.md`|先核对次数上界、全覆盖与缺次，实例化条件逻辑|42、44、55、56 的分支标记、七维误差、真实匹配、接触平衡、协方差与零方差、跨预算比较、标签传递、21+11 区间判据|
|7 内在竞态|C `INTRINSIC.md`、`STABLE-CORE.md`、`PROPER-CORE.md`|[端到端验收通过](../StructureCompetition/Lean/Audit/CHAPTER7.zh.md)，含坏像降维与兼容剖分|表示不变性、全范数与扰动稳定、最小表示、紧纤维实现、三种同伦及确切覆盖数|
|8 矩阵|C `SYMMETRIC.md`、`MATRIX-POLYNOMIAL.md`|P2 三种预算、两域、输入商与稳定核心，P3 误差阈值与见证|系数开集、分块拓扑，`CUBIC-MENUS.md`、`SPACING.md`、`CUBIC-TRANSITION.md` 的有限优化和相变|
|9 张量与覆盖|C 全部 `BINARY-*.md`、`ANGULAR.md`、`WEIGHTED-CUBE.md`|二元模式与二元型分开，分清全局极值、局部极值和一阶平衡|余维一、渐近和有效界、偶径向与三次鞍点、六次阈值及指数覆盖|
|10 应用|C `SHARED-READOUT.md`、`MOMENT-COMPARISON.md`、`TRANSLATED-MATRICES.md`、`ISOLATED-GAPS.md`|真实读出闭包与 [10-X](../StructureCompetition/Lean/Audit/THREE_SHARED.zh.md) 已接通。继续二阶矩比较、平移矩阵和放宽模型|G `THREE-SHARED.md`、`PENCIL-SELECTION.md`、`PAIR-OBSTRUCTION.md`、`SIGNED-GLUING.md`、`COMMON-LABEL.md`、`SCALED-INDEX-67.md`、`SECOND-JET.md`|

## 审核尺度

- 第一关从原文固定对象、假设、量词、范围和 Git 来源，逐一核对 Lean 陈述。依赖缺口单独编号或明确写作条件。
- 第二关按锁定版本干净重建，逐模块 `--trust=0`，逐目标 `#print axioms`，最多允许 `propext`、`Classical.choice`、`Quot.sound`。不接受占位证明、额外公理或依赖运行时计算的捷径。外部证书需可靠性证明与对象连接定理。
- 第三关由独立审计者检查数学链、反例、遗漏和额外假设。第四关要求未参与该证明者从原稿重建目标，另行洁净复现。历史手稿或历史报告的审核字样不自动继承。
- 来源条目数与机器抓取量只用于核对文件范围。正式结论以通过四关的目标为准。
