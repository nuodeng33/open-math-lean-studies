# 形式化实测记录

本轮由 Grokbot 提交 ef465471 新建隔离工作树。十章尚未验收。从本仓库运行 `python3 -IB Monograph/verify_snapshot.py` 可核对当前 Git 提交的源码与验收记录，也可追加本地提交号或树对象。该检查只读取 Git 对象并核对摘要、依赖、模块及公理清单。Lean 的实际重建与导入重放仍按各包命令执行。先看 [命题台账](THEOREM_LEDGER.md)、[P2 分项表](../StructureCompetition/Lean/Audit/STATUS_SYMMETRIC.md)、[ABC 清单](ABC/README.md)、[增量稿](RESEARCH_DELTA.zh.md)。

## Windows 原生，2026-12-23，第二十六轮，第七章端到端验收

- [本章索引](../StructureCompetition/Lean/Audit/CHAPTER7.zh.md) 对应研究提交 `9cb44924` 的 INTRINSIC、STABLE-CORE 和 PROPER-CORE。五组新增 191 个业务模块，具名公理打印 620 项。主工程现有 1,569 个模块、8,395 条公理查询、20,348 个本地声明，其中 15,633 个定理常量。
- Lean 4.37.1 的版本提交及九项依赖与第二十五轮一致。[主核验清单](Audit/Chapter7/verification.json) 按传递导入复用第二十四轮的未变部分。454 个模块在 Windows 严格编译，1,115 个沿用原检查。488 个有本机重放记录，1,081 个沿用原重放。20,348 个本地声明已在同一环境完整扫描。
- [独立盲验](../StructureCompetition/Lean/Audit/CHAPTER7_BLIND.zh.md) 对第七章 283 个模块从空目录编译，全部在内核中重放。复核 1,162 个命名定理和引理、2,549 个本地声明及四份外部重述。没有引入标准三公理以外的依赖。按相对路径排序的源清单 SHA-256 为 `5a3a6f666690c465889a62843ebe25d6c3035fa77e60e6a3aa556076860a9e03`。
- 在仓库根运行 `python3 -IB Monograph/Audit/Chapter7/check.py HEAD` 可把实际导入闭包、源码摘要、主账本与[独立结果](Audit/Chapter7/independent.json) 逐模块对齐。该命令只核对记录，干净构建和重放命令见本章索引。

## Windows 原生，2026-12-23，第二十五轮，第七章同步最小值与三种同伦

- 使用 Lean 4.37.1 及第二十四轮的九项依赖锁定版本，实查编译器和各依赖的 Git 对象与跟踪文件状态。检查范围覆盖主工程 1,538 模块、8,297 项具名公理结果和 20,164 个本地声明，其中 15,499 个为定理常量。完整新环境逐一调用 `collectAxioms`。仅出现标准三公理的子集。
- 新增四个源码组共 162 份业务模块，Intrinsic 110、ProjectionBands 23、ProjectionAxis 13、Triangulation 16。公理打印依次 356、63、49、54 项。四组、各组入口和公理清单，以及依赖变动的四个共同模块均已用 `--trust=0` 编译，警告作错并关闭两种隐式变量选项，随后在导入环境中重放。
- [本轮核验方式](Audit/Chapter7/verification.json) 按源码及全部传递导入判断是否复用。合计有 443 模块在 Windows 严格编译，1,095 模块沿用第二十四轮的逐源检查。457 个模块有本机重放记录，1,081 个不变模块沿用原有重放。源与结果见 [主账本](lean-audit.json)。没有把复用的检查记为一次全书冷构建。
- [主定理与来源](../StructureCompetition/Lean/Audit/PROPER_REALIZATION.zh.md) 给出应用目标和任意闭目标各自的入口。专著第三关已独立审读剖分及应用主证明，第四关的全章独立重建另记。

## WSL Ubuntu，2026-12-23，第二十四轮，弱解方向、孤立误差、有效分类与平面角度

- Lean 4.37.1，commit 6be762c4573d467cf3159beda61a8e74cc269a36。Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf，连同其他八个依赖核对实际 HEAD。
- 空项目构建目录，复用锁定外部包及 Mathlib 官方缓存。默认目标 StructureCompetition、Audit、MonographABC，Audit 直接导入 AxiomsSymmetric、AxiomsExtensions、AxiomsCubic、AxiomsSpacing、AxiomsCubicArithmetic、AxiomsCubicTransition、AxiomsSharedReadout、AxiomsBinaryMode、AxiomsPencilSelection、AxiomsThreeShared、AxiomsMomentComparison、AxiomsBinaryForms、AxiomsRealProjection、AxiomsSemiGeometry、AxiomsTranslatedMatrices、AxiomsIsolatedGaps 和 AxiomsAngular。1,368 个本项目模块通过构建和逐文件 --trust=0。内核从各模块导入环境重放 1,368 项成功，未从空内核重放全部外部依赖。
- [逐文件原始公理清单](lean-audit.json) 中 P0、P1、P3 原审计、P2、ABC、P3 增量、三次族、网格、有理求解、相变、共享读出、双实输入、铅笔、嵌套族、二阶矩、二元型、实投影、半代数几何、平移矩阵、孤立缺口、角度分别 39、53、52、498、38、283、344、95、76、242、201、433、1,977、172、341、1,403、138、171、157、742、320 条，合计 7,775 条。仅含标准三公理的子集。数量含辅助引理和定义。P2、P3 增量、三次族、网格、有理求解、相变、共享读出、双实输入、铅笔、嵌套族、二阶矩、二元型、实投影、半代数几何、平移矩阵、孤立缺口与角度自动列举公开 theorem 和 lemma，其他组采用显式目标列表，仍需核对作者声明覆盖。独立第六章的七条条件引理已在下方的连接包内重新验证。
- 新增 Lean.collectAxioms 对导入的全部本地常量逐一检查，含私有和生成项。共 18,883 项，其中内核标为 theorem 的常量 14,640 项。按模块的数量与公理并集见报告的 environment。扫描模块集合与逐源检查及重放集合完全相同。此统计不代表原稿命题数。
- [第一章迁移](Legacy4371/README.zh.md) 在独立包中构建与重放 128 个模块，逐项打印 4,086 个常量的公理。[预算连接包](Legacy4371/Connections/README.zh.md) 另重放 18 个模块、456 个常量，含 7 个原有局部凸性引理。[33 维定量包](Refinements/README.zh.md) 另经 12 模块重放、241 个常量公理逐项比对。[系数子式](Minors/README.zh.md) 另经 8 模块重放及 782 个常量的逐项比对。历史声明与原稿定量证书的边界见 [迁移记录](MIGRATION_STATUS.md)。
- [逐历史分类](Histories/README.zh.md) 重放 23 模块、447 个常量。[逐历史查询](HistoryIndex/README.zh.md) 另重放 10 模块、213 个常量。[原始图、射线与查询](Extensions/README.zh.md) 重放 8 模块、460 个常量。[首一 16 次构造](EvenAnchor/README.zh.md) 重放 8 模块、171 个常量。[Taylor32 补证](TaylorProofs/README.zh.md) 从三个上游包取 13 模块重新构建重放，另重建重放 9 个本包模块、核对 410 个常量。[34 权重数值与邻域](Chart34Exact/README.zh.md) 单独重建重放 4 个实际依赖与 10 个本包模块。[复同次稠密性](ComplexChart/README.zh.md) 从空目录重建重放 4 个实际依赖与 7 个本包模块，核对本包 124 个常量。各包都从固定核心出发，复验命令见各自说明。
- 四个固定 Git 树、旧工程依赖图、ABC 清单均已复算。全书其余材料未据此认定通过。

[有序 B 的独立证明](OrderedB/README.zh.md) 单独依赖已核验的核心。在无本包对象的新目录中，19 个模块均通过严格编译和逐个导入重放。1,038 项本地常量与 241 条具名证明的公理都属于标准三项的子集。[第三关](Audit/ORDERED_B_REFEREE.zh.md)与[第四关](Audit/ORDERED_B_BLIND.zh.md)均已通过。另见[消元核对](ABC/ReviewB/TRANSFER.zh.md)与[反射复审](ABC/ReviewB/README.zh.md)，复审的总偶性依据为独立计算和经典论证，未将求解器输出计作 Lean 证明。

## 在新检出中复算

要求可读到 [四树索引](SOURCE_INDEX.md) 所列 Git 对象、Python 3.10+、指定 Lean 与 Lake。无 elan 时把指定版本 bin 放入 PATH。仅在新检出或专用副本内执行。

```sh
python3 Monograph/source_index.py --check
python3 Monograph/legacy_deps.py --check
python3 Monograph/ABC/inventory.py --check
python3 Monograph/Lean/check.py --lean lean
cd StructureCompetition/Lean
lake exe cache get
python3 verify.py --jobs 3 --replay --report /tmp/mf25-lean-audit.json
```

新增声明后按模块维护生成器，执行 python3 verify.py --generate，再检查模块和命名空间。[P2 盲审](../StructureCompetition/Lean/Audit/P2_BLIND_FINAL.zh.md) 复现的是 bd25ca5e 的 489 项快照。另外 9 项为盲审附录的推论和解析坐标补强。P3 分块审查见 [专题报告](../StructureCompetition/Lean/Audit/STATUS_BLOCKS.zh.md)。 P3 §2–3 见 [极大闭像](../StructureCompetition/Lean/Audit/MAXIMAL.zh.md) 与 [系数稳定性](../StructureCompetition/Lean/Audit/STATUS_COEFFICIENTS.zh.md)。 [P3 独立盲审](../StructureCompetition/Lean/Audit/P3_BLIND_FINAL.zh.md) 另行重建及重放了 36 个模块，记录了各组的语义边界，未将整章判为完成。 冻结包后增加的 [三次族与菜单](../StructureCompetition/Lean/Audit/CUBIC.zh.md) 和 [全线误差](../StructureCompetition/Lean/Audit/GLOBAL.zh.md) 的第三、四关分别跟踪。 第八轮 [独立数学审查](../StructureCompetition/Lean/Audit/CUBIC_REFEREE.zh.md) 覆盖 42 份增量源码，包含 [有限优化](../StructureCompetition/Lean/Audit/FINITE_MENUS.zh.md)、[零高度极限](../StructureCompetition/Lean/Audit/LIMIT.zh.md) 与 [临界容差](../StructureCompetition/Lean/Audit/CRITICAL.zh.md)。[第一章第二批的第三关](Audit/FOUNDATIONS_REFEREE.zh.md) 限于 01-M、01-30-Q、01-30、01-31 精确成本、01-D 及 01-ABC 输出层。

[三次族独立盲审](../StructureCompetition/Lean/Audit/CUBIC_BLIND.zh.md) 针对第八轮冻结输入的 101 个相关模块。另见第九轮 [整数搜索](../StructureCompetition/Lean/Audit/ALGORITHM.zh.md) 与 [网格定理及反例](../StructureCompetition/Lean/Audit/SPACING.zh.md)。后两项未使用旧审查结果作为独立验收。

[第十轮的数学复审](../StructureCompetition/Lean/Audit/GRID_ARITHMETIC_REFEREE.zh.md) 核对了网格、路径、搜索、[可执行精确判号](../StructureCompetition/Lean/Audit/ARITHMETIC.zh.md) 和相变的极限函数，当时尚未从离散游戏推得两种渐近律。额外推论以 [Bottleneck](../StructureCompetition/Lean/Audit/BOTTLENECK.zh.md) 的量词为准。

[网格、算术和连续相变函数的独立复验](../StructureCompetition/Lean/Audit/GRID_ARITHMETIC_BLIND.zh.md) 覆盖第十轮中相关的 136 模块，未含后续新增模块。

[第十一轮固定高度盲审](../StructureCompetition/Lean/Audit/TRANSITION_FIXED_BLIND.zh.md) 独立复现 137 个模块。第十二轮完整验收对象为 chapter8f，早期 8d 与 8e 的失败或中止均不计为整包通过。[临界相变](../StructureCompetition/Lean/Audit/CRITICAL_TRANSITION.zh.md) 和[矩阵补证](../StructureCompetition/Lean/Audit/MATRIX_SUPPLEMENT.zh.md) 另有数学复审和同一次 173 模块独立复验。逐源扫描中 1,668 项显式打印使用三条标准公理，4 项使用 propext 和 Quot.sound，3 项只使用 propext，另有 3 项无公理依赖。验证器默认每批至多 12 个模块，逐一执行发行版 LeanChecker.replayFromImports，批间退出进程。参数 `--replay-batch 0` 可改用发行版命令行。

第一章独立盲审已覆盖 [128 模块核心及 18 模块连接](Audit/FOUNDATIONS_BLIND.zh.md)、[23 模块带标签历史](Audit/HISTORIES_BLIND.zh.md)及 [8 模块 16 次构造](Audit/EVEN_ANCHOR_BLIND.zh.md)。依赖与范围以各报告的冻结版本为准。

[原稿根式判号的独立复现](../StructureCompetition/Lean/Audit/DYADIC_BLIND.zh.md) 覆盖 95 个模块，含 16 个直接模块、76 个公开目标、6,356 组根式和 600 组游戏。本轮新增的[共享读出](../StructureCompetition/Lean/Audit/SHARED_READOUT_LIMIT.zh.md) 25 份源码及[双实输入](../StructureCompetition/Lean/Audit/BINARY_MODE.zh.md) 21 份源码已合并重放，分别有[独立数学审查](../StructureCompetition/Lean/Audit/SHARED_READOUT_REFEREE.zh.md)和[首批审查](../StructureCompetition/Lean/Audit/BINARY_MODE_REFEREE.zh.md)，第四关另记。

第一章 [11 张单项式图](RealDegrees/README.zh.md) 的 16 个模块用全新输出目录编译并逐一导入重放。855 项逐个核对公理，具名证明 79 条。独立反向区间复算 255 行、11 个负测试，结果摘要为 `7fe52c36a1fdf8fb4e13c4c53d8d5b5ee41d30173cc226f55fc14836fa0b2674`。

[01-RD 第四关](Audit/REAL_DEGREES_BLIND.zh.md) 在独立环境核对 255 行、6,113 个差商区间，并重新构建和重放 16 个模块。[05-SEG 与 05-QB](BudgetAsymptotics/README.zh.md) 从新目录重建 1 个上游和本地 28 个模块，逐模块核对公理、导入重放。作者与第二套复建输出的 454 个本地常量逐项记录摘要均为 `9a973317703c1cfcaf0570f5ff1ba00dc1671a43df63023d35fb857693691aca`。其后[独立数学审查](Audit/BUDGET_ASYMPTOTICS_REFEREE.zh.md)和[独立复现](Audit/BUDGET_ASYMPTOTICS_BLIND.zh.md)通过。0.613 仍仅为整数长度的估计。

[01-SPEC](Spectra/README.zh.md) 从核验核心开始，在同一新目录分别对 26 个实际导入和 7 个本包模块执行严格编译和逐项重放。90 个本地常量和 47 个具名证明的公理在允许范围。另有 [9 个公开接口复验](Audit/SPECTRA_BLIND.zh.md)。

[10-X](../StructureCompetition/Lean/Audit/THREE_SHARED.zh.md) 在 R/G THREE-SHARED §5 所指的实际空间上完成。独立[第三关](../StructureCompetition/Lean/Audit/THREE_SHARED_REFEREE.zh.md)与[第四关](../StructureCompetition/Lean/Audit/THREE_SHARED_BLIND.zh.md)均通过。后者复建 Nested 的导入闭包 83 个模块，逐项重放并核对 1,857 项常量和 737 条具名打印。该范围含 20 个 ThreeShared 模块及其 172 个公开目标。第十六轮的整包审核另外包括 58 个 BinaryMode 模块与 34 个 PencilSelection 模块。

[01-G、01-F、01-B2](Generic32/README.zh.md) 的 24 模块在核对原始 23 个 Git 对象后从空目录重建、重放，1,929 个常量的逐项依赖与公理记录摘要为 `53d6ccdf89bb20c026ee990f9fdcc0a525d8afd183c7d2fa1d18b4cf7c83e8c9`。524 条具名证明。

[第五章递减宽度构造](TaperedConstruction/README.zh.md) 第二套私有构建重建并重放 11 个 Connections、24 个 BudgetAsymptotics 和 44 个本包模块。887 条逐项打印与常量公理扫描一致，257 条具名证明。第二套逐项记录 SHA-256 为 `60667f2399590c800ccaefae1656bb2f2c6c7b36e82c4336a812d2fe40126e40`。已完成[独立数学复审](Audit/TAPERED_CONSTRUCTION_REFEREE.zh.md)和[独立盲审](Audit/TAPERED_CONSTRUCTION_BLIND.zh.md)。具体分层电路与原文构造不同，核验范围是实精确覆盖和前向估计。

[01-G、01-F、01-B2 独立重建](Audit/GENERIC32_BLIND.zh.md) 在私有目录复算全部 24 个模块，记录摘要相同。仓库根执行 `python3 -IB Monograph/Audit/recompute_generic32.py MatrixFormal` 可另验两条分支的系数行列式、采样行列式及指定切片球，还包括 36 个归一化回代样本。

[Wires32](Wires32/README.zh.md) 在中断后另起空目录完整重建和重放，11 模块、868 个常量，191 条具名证明。独立复现的两份记录逐字节相同，第三关及盲审复算两组采样行列式为模 101 下的 97 和 1。

第十七轮使用 chapter10d-lean.tar 的相同源码从空目录完成重建和全体重放，首次运行中断在 276 项，仅计后一次 454/454 完整运行。3,125 项显式公理打印用三条标准公理，9 项只用 propext 和 Quot.sound，7 项只用 propext，3 项无依赖。独立复验包括[有效及原始对称模型的 9 项补证](../StructureCompetition/Lean/Audit/P2_SUPPLEMENT_BLIND.zh.md)、[共享读出](../StructureCompetition/Lean/Audit/SHARED_READOUT_BLIND.zh.md)、[双实输入](../StructureCompetition/Lean/Audit/BINARY_MODE_BLIND.zh.md)和[二阶矩对偶](../StructureCompetition/Lean/Audit/MOMENT_DUAL_BLIND.zh.md)。

第十八轮章内清单覆盖 50 个 BinaryForms、61 个 PencilSelection、29 个 MomentComparison 业务模块。3,552 条显式打印依赖三条标准公理，9 项只用 propext 和 Quot.sound，7 项只用 propext，3 项无依赖。[独立复验](../StructureCompetition/Lean/Audit/MOMENT_COMPARISON_BLIND.zh.md) 对二阶矩部分另从原稿复建 31 个模块，重核 424 项常量和 10 个外部测试，范围至式 (8)。

[原始乘法预算入口](Original32/README.zh.md) 核对 R 的 30 项导入和传递闭包中 157 个原始 Git 对象。复用 120 份核心迁移，重新编译重放 37 个跨包上游和 4 个本包模块。47 个常量、10 个具名证明，公理只用允许子集。[独立复核](Audit/ORIGINAL32_REFEREE.zh.md) 对比每个节点的可达集，[独立复现](Audit/ORIGINAL32_BLIND.zh.md) 另行复算两图雅可比并重建包。

[反向界](ReverseBounds/README.zh.md) 从空包目录重建并重放 78 个上游模块及 32 个本包模块。390 个本地常量，304 个定理常量，183 个具名证明。详细记录 SHA-256 为 `6075595a3d71831a822abfbb5aaeb3e76d0bb121519407f6d60213faa05b5a6e`。[第三关](Audit/REVERSE_BOUNDS_REFEREE.zh.md)与[第四关](Audit/REVERSE_BOUNDS_BLIND.zh.md)通过。次数上限的适用范围见原稿与台账。

第十九轮在空项目构建目录完成 8,925 项构建任务，新增后共 81 个 BinaryForms、90 个 PencilSelection、40 个 MomentComparison、17 个 RealProjection 业务模块。4,010 条显式记录用到三条标准公理，9 条只用 propext 和 Quot.sound，7 条只用 propext，3 条无公理依赖。实投影至 Quantifiers 的[独立复现](../StructureCompetition/Lean/Audit/REAL_PROJECTION_BLIND.zh.md)另行逐模块编译重放，覆盖 16 个源和 219 个常量。

[KhanBounds](KhanBounds/README.zh.md) 与 [CutRanks](CutRanks/README.zh.md) 两次分别从空包目录重建和重放相同的 107 个上游模块，再各验 17 和 21 个本包模块。前者核对 288 个常量、223 个定理常量及 64 个具名证明，通过[独立数学复核](Audit/KHAN_BOUNDS_REFEREE.zh.md)和[独立重建](Audit/KHAN_BOUNDS_BLIND.zh.md)。后者核对 213 个常量、168 个定理常量及 91 条具名证明，独立两关另记。均为无中间次数限制的原模型。

第二十轮 9,233 项构建任务通过。138 个 BinaryForms、150 个 PencilSelection、52 个 MomentComparison、21 个 RealProjection、6 个 SemiGeometry 业务模块进入本轮。4,712 条显式记录使用三标准公理，9 条只用 propext 和 Quot.sound，7 条只用 propext，4 条不含公理。二阶矩后续 23 项及实投影后续 5 项的独立重建详见[二阶矩](../StructureCompetition/Lean/Audit/MOMENT_EXTENSION_BLIND.zh.md)和[增长](../StructureCompetition/Lean/Audit/REAL_PROJECTION_GROWTH_BLIND.zh.md)。

第二十一轮 9,459 项构建任务完成，表中含 BinaryForms 173、PencilSelection 190、SemiGeometry 43 个业务源。5,234 项打印依赖标准三公理，11 项只依赖 propext 和 Quot.sound，7 项只依赖 propext，4 项无公理。第七章完整的有限分量、稳健输出稠密性与维数下降均已纳入原始接口。详见[分量与稳定核](../StructureCompetition/Lean/Audit/SEMI_GEOMETRY.zh.md)。

第 5 章 [Variations](Variations/README.zh.md) 以已验证的 128 模块核心为起点，另在空目录严格重建和重放 127 个实际依赖及 32 个本包模块。逐项检查 480 个常量，含定理常量 358、源码具名证明 156。只依赖标准三项子集。逐项记录 SHA-256 为 `f0f5811e9b057b401038ad313116681e6d809ee36806985beb569bc2fe5f20f6`，打包的审计清单为 `bff54fbd239abea64e2b82ca8418172feabc3d7f0470950add6a6ca95884eb1c`。独立审查还以原始实程序与恰次量词重述了子集计费和闭包障碍。

第 5 章 [ShiftProfiles](ShiftProfiles/README.zh.md) 在已验证的核心外，另由源码重建并重放 158 个实际依赖和 36 个本包模块。核对 394 个本地常量，含 326 个定理常量、134 个具名证明，仅标准三公理的子集。逐项记录 SHA-256 为 `5f06ffb75e69f13a61fd98832ac32f5110abdd4c916b564202f631d4290edb75`，归档摘要和重跑命令见包说明。

第二十二轮 9,703 项构建任务通过，979 个本地模块从各自的导入环境重放。5,766 项打印依赖标准三公理，11 项只依赖 propext 和 Quot.sound，7 项只依赖 propext，9 项无公理。本轮固定 PencilSelection 236、BinaryForms 199、TranslatedMatrices 30、IsolatedGaps 4 个业务源。导出清单和源码按同一 Git 树生成。独立审查只覆盖各自报告指明的范围。

[第五章枢轴特化](Specialization/README.zh.md) 以已验证的核心为起点，158 个上游及 23 个本包模块另经严格重建、重放。共 246 项常量、181 项定理常量、93 项具名证明，仅依赖标准三公理子集。逐项记录 SHA-256 为 `5c2e7c472872c2b37370ad9b7488fb06a0a289c2494c156ad5377daa921e00b9`。见[独立数学校核](Audit/SPECIALIZATION_REFEREE.zh.md)和[盲审重建](Audit/SPECIALIZATION_BLIND.zh.md)。

第二十三轮 10,127 项构建任务通过，1,136 个本地模块从各自的导入环境完整重放。6,546 项输出依赖标准三公理，14 项只依赖 propext 和 Quot.sound，2 项只依赖 propext 和 Classical.choice，7 项只依赖 propext，10 项无公理。本轮固定 PencilSelection 270、BinaryForms 283、IsolatedGaps 43 个业务源。导出入口与公理清单来自同一 Git 树，各独立复核范围见命题台账。

[Packing](Packing/README.zh.md) 先从源码重建及重放 180 个上游模块，另验证本包 35 个模块。核对 398 个本地声明，321 个定理常量，154 条具名证明。独立重建的逐项报告 SHA-256 为 `94b34a88d0b8970342e93a16a8e1e2824d1919a1829892388f0cd00fcbf8af54`，原始记录和仓库文件逐项一致。另见[数学审查](Audit/PACKING_REFEREE.zh.md)与[盲审复现](Audit/PACKING_BLIND.zh.md)。

[Pools](Pools/README.zh.md) 从锁定核心重建、重放 214 个实际依赖及 33 个本包模块。核对本包 361 个常量，含 236 个定理常量、106 个具名证明，公理均在标准三项之内。逐项记录 SHA-256 为 `f5ebc5eb9143f82314d17e183030018bf597aaa3b9d7d0310ccd37f85d74c657`。见[数学审查](Audit/POOLS_REFEREE.zh.md)和[盲审复现](Audit/POOLS_BLIND.zh.md)。

[SharpLimits](SharpLimits/README.zh.md) 以核验过的核心为起点，246 个依赖和 15 个本包模块独立重建重放。审查 168 项本地常量，其中定理常量 139 项、具名证明 59 条。仅标准三公理子集。逐项报告 SHA-256 为 `ef811a2d130d30c579a14e3ee7dc13d3f1616a764b77c2fedfd8cbe898cf8e22`。见[独立审查](Audit/SHARP_LIMITS_REFEREE.zh.md)和[盲审](Audit/SHARP_LIMITS_BLIND.zh.md)。

[DiffuseObstruction](DiffuseObstruction/README.zh.md) 重建重放 260 个依赖、13 个本包模块，含 129 个常量、95 个定理常量及 37 个具名证明。逐项记录为 `31d26583cec96a63dde1fe42669d94316c996df8700ad51833c14a1c8e3d7e87`。[RawDispersion](RawDispersion/README.zh.md) 另重建重放 271 个依赖与五个本包模块，含 12 个常量和五个具名证明，逐项摘要 `c792e00880d9e7287188de90809b38481d7c5316593968fe78d872112edb988f`。两包仅用标准三公理的子集。

[ProjectiveSections](ProjectiveSections/README.zh.md) 的上游 180 个模块、本包 20 个模块均已严格核验重放。本包 167 个常量，其中定理常量 131 个，具名证明 64 个。逐项报告 SHA-256 为 `ff6428c0fe6aa4631aa5d5bdc8f2fb6acc7d5254d95be0ce4012179ba90d3a9a`。见[数学审查](Audit/PROJECTIVE_SECTIONS_REFEREE.zh.md)与[盲审复现](Audit/PROJECTIVE_SECTIONS_BLIND.zh.md)。

[LocalFlags](LocalFlags/README.zh.md) 的上游 199 个模块、本包 20 个模块均已严格核验重放。本包 209 个常量，其中定理常量 171 个，具名证明 81 个。逐项报告 SHA-256 为 `13466574f6b9875285a30f6861ceedb92597942cbde7224ce69e6a001a4f4b66`。见[数学审查](Audit/LOCAL_FLAGS_REFEREE.zh.md)与[盲审复现](Audit/LOCAL_FLAGS_BLIND.zh.md)。

[RecordedFlags](RecordedFlags/README.zh.md) 的上游 218 个模块、本包 6 个模块均已严格核验重放。本包 52 个常量，其中定理常量 28 个，具名证明 19 个。逐项报告 SHA-256 为 `b93255ee389aaa22417c5e7a2de26ad399a58cfbe889ec56b243e5ac75a746a8`。见[数学审查](Audit/RECORDED_FLAGS_REFEREE.zh.md)与[盲审复现](Audit/RECORDED_FLAGS_BLIND.zh.md)。

第二十四轮的干净构建共 10,593 个 Lake 作业。严格编译、逐源摘要核对和从各自导入环境重放的模块集合均为 1,368 项。7,775 次显式公理打印中，7,736 条用三项标准公理，18 条仅用 `propext` 和 `Quot.sound`，10 条无公理，8 条仅用 `propext`，3 条仅用 `propext` 和 `Classical.choice`。二元型的有效分类和渐近结论已有独立数学审查与盲审复现。角度、铅笔与孤立缺口按各自审查报告的范围计入，完整批次仍有待审部分。

[StableProfiles](StableProfiles/README.zh.md) 的上游 218 个模块、本包 13 个模块均已严格核验重放。本包 196 个常量，其中定理常量 137 个，具名证明 96 个。逐项报告 SHA-256 为 `7ddfa675c18d99e92b719427d749c855e0e716561aa19e38bb21a4981f121a9c`。见[数学审查](Audit/STABLE_PROFILES_REFEREE.zh.md)与[盲审复现](Audit/STABLE_PROFILES_BLIND.zh.md)。

[CostFlatness](CostFlatness/README.zh.md) 的上游 230 个模块、本包 13 个模块均已严格核验重放。本包 120 个常量，其中定理常量 95 个，具名证明 65 个。逐项报告 SHA-256 为 `7e77909541c99d651eb583eecf6fefa5478d1fd76077ffedfb18dcb266e06b46`。见[数学审查](Audit/COST_FLATNESS_REFEREE.zh.md)与[盲审复现](Audit/COST_FLATNESS_BLIND.zh.md)。

[CostTransport](CostTransport/README.zh.md) 的上游 242 个模块、本包 14 个模块均已严格核验重放。本包 125 个常量，其中定理常量 101 个，具名证明 61 个。逐项报告 SHA-256 为 `4b52b37c496f42ca5659445f450994f004d7fc49ec185e780a109fa555558f04`。见[数学审查](Audit/COST_TRANSPORT_REFEREE.zh.md)与[盲审复现](Audit/COST_TRANSPORT_BLIND.zh.md)。

[CostWindows](CostWindows/README.zh.md) 的上游 255 个模块、本包 8 个模块均已严格核验重放。本包 72 个常量，其中定理常量 49 个，具名证明 25 个。逐项报告 SHA-256 为 `45baa1940ac3a95c5b38e984e6b183de30de48c0a671d78f02072d9f43cae47f`。见[数学审查](Audit/COST_WINDOWS_REFEREE.zh.md)与[盲审复现](Audit/COST_WINDOWS_BLIND.zh.md)。

本次独立复验按上游模块、源码和既有重放记录逐项匹配，复用已核验的上游对象，分别重编和重放 48 个本地模块。各包的 `check.py` 支持从同一固定核心重新编译整个传递依赖。

[WitnessRows](WitnessRows/README.zh.md) 的上游 181 个模块、本包 7 个模块均已严格核验重放。本包 91 个常量，其中定理常量 77 个，具名证明 27 个。逐项报告 SHA-256 为 `4429f6bd612383530f7b34207cb6132e4581ba62b0cdc313f760ec27f161a20b`。见[数学审查](Audit/WITNESS_ROWS_REFEREE.zh.md)与[盲审复现](Audit/WITNESS_ROWS_BLIND.zh.md)。

[WitnessSampling](WitnessSampling/README.zh.md) 的上游 187 个模块、本包 9 个模块均已严格核验重放。本包 90 个常量，其中定理常量 67 个，具名证明 36 个。逐项报告 SHA-256 为 `68ab1ab2fd9e831476d16900bcfc851f2dd64f5418eeac739d557d983cbee95c`。见[数学审查](Audit/WITNESS_SAMPLING_REFEREE.zh.md)与[盲审复现](Audit/WITNESS_SAMPLING_BLIND.zh.md)。

[WitnessCodes](WitnessCodes/README.zh.md) 的上游 195 个模块、本包 14 个模块均已严格核验重放。本包 70 个常量，其中定理常量 54 个，具名证明 40 个。逐项报告 SHA-256 为 `541c6f3ae1849d026cd3fdb7dc23176d768e22909e7d1dfd67017e660fbfcbee`。见[数学审查](Audit/WITNESS_CODES_REFEREE.zh.md)与[盲审复现](Audit/WITNESS_CODES_BLIND.zh.md)。

[TerminalTests](TerminalTests/README.zh.md) 的上游 273 个模块、本包 10 个模块均已严格核验重放。本包 70 个常量，其中定理常量 50 个，具名证明 21 个。逐项报告 SHA-256 为 `00b9467c2f2ed99ca66bbbb94d2e5d3e991f785e379e6bd3423351141696d67a`。见[数学审查](Audit/TERMINAL_TESTS_REFEREE.zh.md)与[盲审复现](Audit/TERMINAL_TESTS_BLIND.zh.md)。

[TerminalTree](TerminalTree/README.zh.md) 的上游 282 个模块、本包 9 个模块均已严格核验重放。本包 79 个常量，其中定理常量 58 个，具名证明 19 个。逐项报告 SHA-256 为 `b81ed9e338a155dd45f084f37cd10efe383a3760af8219b606ed6cacd1322aa7`。见[数学审查](Audit/TERMINAL_TREE_REFEREE.zh.md)与[盲审复现](Audit/TERMINAL_TREE_BLIND.zh.md)。

这五包另独立核对上游源码和重放记录，复用相符的上游对象并重建重放 49 个本地模块。合计 400 个常量，306 个定理常量。结论只覆盖各 README 中写明的量词。

[KhanSieve](KhanSieve/README.zh.md) 的上游 123 个模块、本包 37 个模块均已严格核验重放。本包 576 个常量，其中定理常量 444 个，具名证明 141 个。逐项报告 SHA-256 为 `cca28032750d8068a218a04354a7d54e2498d862f02b27dca6fc8a8c48671438`。见[数学审查](Audit/KHAN_SIEVE_REFEREE.zh.md)与[盲审复现](Audit/KHAN_SIEVE_BLIND.zh.md)。

十至十三门的 24 个有限初值均由内核求值。作者与独立重建各自从固定核心重编并重放上游及本包共 160 个模块。37 个 Lean 源、校验器、声明表和公理清单共 40 个文件与独立副本逐字节一致。576 项公理打印中，93 项无公理，72 项仅用 `propext`，17 项仅用 `propext` 和 `Quot.sound`，394 项用三项标准公理。

[FrequencyPacking](FrequencyPacking/README.zh.md) 直接使用固定核心，8 个本包模块均已严格核验重放。本包 74 个常量，其中定理常量 62 个，具名证明 33 个。逐项报告 SHA-256 为 `55b3398b12e6851aa0b02b5e3b2d457aa2fc6998290f187ba16d775639abef17`。见[数学审查](Audit/FREQUENCY_PACKING_REFEREE.zh.md)与[盲审复现](Audit/FREQUENCY_PACKING_BLIND.zh.md)。

[DiscreteFourier](DiscreteFourier/README.zh.md) 的上游 7 个模块、本包 9 个模块均已严格核验重放。本包 77 个常量，其中定理常量 69 个，具名证明 45 个。逐项报告 SHA-256 为 `dff5d6ecd01ced5f910d4661e82ffca81e3a457ba76b9f4a1053d51ace85aeb6`。见[数学审查](Audit/DISCRETE_FOURIER_REFEREE.zh.md)与[盲审复现](Audit/DISCRETE_FOURIER_BLIND.zh.md)。

[FourierSharing](FourierSharing/README.zh.md) 的上游 15 个模块、本包 11 个模块均已严格核验重放。本包 100 个常量，其中定理常量 73 个，具名证明 38 个。逐项报告 SHA-256 为 `e8568225f6b0561f76366faec48c18cd519cb59d6fb692e9b216804a7d593d98`。见[数学审查](Audit/FOURIER_SHARING_REFEREE.zh.md)与[盲审复现](Audit/FOURIER_SHARING_BLIND.zh.md)。

三包的独立复验从已核对的核心和上游对象出发，重编并重放 28 个本地模块，共 251 个常量，含 204 个定理常量。

[MinimumSample](MinimumSample/README.zh.md) 的上游 15 个模块、本包 8 个模块均已严格核验重放。本包 52 个常量，其中定理常量 43 个，具名证明 20 个。逐项报告 SHA-256 为 `4f58489d43a79d3c54bd5f3153b4a884ef4b3be0d417d11fb7984fd7cb48bb67`。见[数学审查](Audit/MINIMUM_SAMPLE_REFEREE.zh.md)与[盲审复现](Audit/MINIMUM_SAMPLE_BLIND.zh.md)。

[WeightedActivation](WeightedActivation/README.zh.md) 的上游 7 个模块、本包 5 个模块均已严格核验重放。本包 29 个常量，其中定理常量 21 个，具名证明 15 个。逐项报告 SHA-256 为 `843c910d657fa1cd50ccff22a35ca22614f1908afae82ecdd85a2af7a5acea4e`。见[数学审查](Audit/WEIGHTED_ACTIVATION_REFEREE.zh.md)与[盲审复现](Audit/WEIGHTED_ACTIVATION_BLIND.zh.md)。

两包另各自核对并复用已重放的上游对象，重新编译和重放 13 个本地模块，共 81 个常量，含 64 个定理常量。
