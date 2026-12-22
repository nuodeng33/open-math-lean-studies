# 版本迁移与复现

## 现有验证范围

|材料|基线|本轮已做|下一条具体义务|
|---|---|---|---|
|四分支|[完整 SHA 与来源索引](SOURCE_INDEX.md)|枚举全部 Git 树，读取每个 Markdown 与 Lean 源对象，提取标题、声明和勘误候选；选择首批命题审查|逐条补录剩余原文量词与证明依赖。TSV 的生成不计为数学复核。|
|MatrixFormal|四树相同，Lean 4.24.0，Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`|保留原文件与锁定版本。选七个出口，生成含自身的 114 个不同模块[导入顺序](LEGACY_IMPORTS.md)|七出口依赖和后继包已在独立副本迁移，详见下方各批。五系数投影、函数域交换及 product24 双支见 [Wires32](Wires32/README.zh.md)。|
|ABC 历史|S 与 H，R 与 F 下没有 synthesis 目录|见 [迁移清单](ABC/README.md) 与 [奇偶审计](ABC/B_PARITY_AUDIT.zh.md)|保留源 SHA 和修订关系。按局部证书、方程组、原始图分层，不能用算术装配替代几何连接。|
|高维竞态|F `StructureCompetition/Lean/`，Lean 4.37.1，Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`|核对 P0、P1、P2、P3 的关键声明与历史审计；R 与 F 的 INTRINSIC、STABLE-CORE、SYMMETRIC、MATRIX-POLYNOMIAL 四稿无差异|P2 的实际组件连接见专项状态记录。P0、P1 和 P3 的额外前提及遗留空缺见 [未决表](OPEN_PROBLEMS.md)。|
|第六章条件推论|R 的 TYPICAL-COST §3|新增 [LocalConvexity.lean](Lean/LocalConvexity.lean)，仅用 Lean 4.37.1 自带 Std。Windows 与 WSL Ubuntu 均在各自临时空目录生成 olean，七项声明在 `--trust=0` 下均仅标准三公理。|把 `Inputs` 八个字段分别落实到真实几何对象。安排独立数学审计和盲审。|

全源字面扫描的唯一命中是历史 `ReflectionTenthWide31.lean:10` 英文文档注释中的动词 `admit`。该扫描不能验证导入、公理、声明是否可编译或定理是否等价。

## 重建步骤

在含四个 Git 快照的克隆根目录执行。若用浅克隆，先从源仓库取得 [来源索引](SOURCE_INDEX.md) 所列四条分支在固定提交处的树和文件。使用 Python 3.10+ 与 Git。Lean 检查使用已安装的 4.37.1，支持指定绝对路径。

```sh
python Monograph/source_index.py --check
python Monograph/legacy_deps.py --check
python Monograph/Lean/check.py --lean lean
```

若要查看未压缩的逐文件索引，在第一个命令后追加 `--out Monograph/.scan`，目录需为空或尚不存在。明细由提交和脚本确定，摘要包括三个文件的 SHA-256。历史命中与本轮新增模块分开核对。

`Lean/check.py` 先核对二进制版本与提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，再将唯一源码复制进新的临时目录。从头生成编译对象，断言退出码、目标清单、每条公理输出及白名单。没有依赖 Mathlib，也未加载项目的旧缓存。该复现只覆盖 06-B、06-M、06-D、06-F、06-S、06-I、06-T，另由独立连接包接到实际电路模型。

## 第一章第三批迁移

[Legacy4371](Legacy4371/README.zh.md) 单独使用 Lean 4.37.1，保留 MatrixFormal 原版。七项选定出口所依赖的全部 114 个历史模块及 6 个额外旧模块已对照原始 Git blob。加上 6 个新模块、导入根和审计，128 个模块从空目录重建、严格编译并重放。1,102 条具名证明，4,086 个常量逐项打印公理。[逐项台账](Legacy4371/DECLARATIONS.tsv) 和 [核心快照](Legacy4371/AUDIT.json) 分别对照来源及证据。

[连接层](Legacy4371/Connections/README.zh.md) 保持原件 LocalConvexity.lean 不变，对 16 个新增模块、算术原件和审计模块重复构建及重放。124 条具名证明含原来 7 条。456 个常量接受白名单检查。已核对 [连接证据](Legacy4371/Connections/AUDIT.json) 中每个文件、原算术模块与核心源码指纹之间的关系。

01-30、01-31 的精确部分、01-D、01-ABC 输出覆盖和 01-30-Q 已由[第二批独立数学审查](Audit/FOUNDATIONS_REFEREE.zh.md) 核对。第三批增加同次与全输出比较、开像和完整秩、Taylor32、D(6) 和五门、一般预算及跨预算连接。其后已完成[第三关补审](Audit/FOUNDATIONS_EXTENDED_REFEREE.zh.md)和[第四关](Audit/FOUNDATIONS_BLIND.zh.md)。不得由覆盖选定依赖闭包推断整部第一章、全部历史证明或原猜想已经完成。

## 第一章定量补证

[Refinements](Refinements/README.zh.md) 复用已验证的 4.37.1 核心，按目标闭立方分别给出残差分子 117354 和 2136 的原稿上界、预条件器精确范数、收缩、位移和原六门程序连接。逐行核对保持两组 33 维原数据，未改动旧工程。定量包的公理与重放单列。核心补审范围和未迁原件见[第三关记录](Audit/FOUNDATIONS_EXTENDED_REFEREE.zh.md)。

## 第一章第二组原件及补证

[Extensions](Extensions/README.zh.md) 独立迁入 34 权重图的两份原件、单项式普通射线及无约束六门查询，保存原始 Git blob 清单。旧版访问私有声明的语法改用模块制 `import all`。新切锥定义显式核验扰动趋零。新增两处连接分别把采样邻域接回系数、把精确次数开盒推广到所有自然数预算。另有 [Histories](Histories/README.zh.md) 的实际因子次数分类与 [EvenAnchor](EvenAnchor/README.zh.md) 的原稿系数子式，均为旧核外的新证明。

## 实主开集与五重根

[Generic32](Generic32/README.zh.md) 逐项核对 [23 个原始 blob](Generic32/check.py)，保留数学命名空间和参数条件。代码采用模块制，显式引用所需的私有定义，拆分了 B 图的高次系数消元。23 个证明模块和审计入口重建、重放、1,929 个本地常量与 [524 条具名证明](Generic32/DECLARATIONS.tsv) 通过。两组实分支、相对开缺口与奇数判据的量词见[独立数学审查](Audit/GENERIC32_REFEREE.zh.md)。

## 旧工程的乘法预算入口

按 R 的 [MatrixFormal.lean](../MatrixFormal/MatrixFormal.lean) 逐层取本地导入。32 个直接的 MatrixCertificates 入口中，Result 和 FullFourPencil 所在的四节点配点积分问题有 19 个依赖文件（含入口）。余下 30 个乘法预算入口的依赖闭包恰为 157 个原始文件。两个集合无交集，合计 176 个。已逐项核对 [Legacy4371](Legacy4371/AUDIT.json) 的 120 份、[Extensions](Extensions/AUDIT.json) 的 4 份、[Generic32](Generic32/AUDIT.json) 的 23 份和 [Wires32](Wires32/AUDIT.json) 的 10 份原始对象。此统计只含原始 Lean 源，另加的证明和审计根不计入 157，也没有由迁移文件数推断所有数学手稿皆获形式化。
