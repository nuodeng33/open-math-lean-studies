# 第一章旧工程的 Lean 4.37.1 独立迁移

第一批包含 15 个历史模块，另有导入根和公理检查模块。逐声明记录见 [DECLARATIONS.tsv](DECLARATIONS.tsv)，构建、原件 Git blob、版本和重放范围见 [AUDIT.json](AUDIT.json)。本批只完成下表的基础引理，尚未完成任何一个 [七项出口](../LEGACY_IMPORTS.md)。独立数学审查和独立盲审待办。

## 证据和边界

以固定研究快照 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MatrixFormal` 子树 `6e996dd0fe31e449994d1fc7e078f471beb252dc` 为原件。其他三个快照共用此子树。每条声明以“01 加完整 Lean 名”标识，原件路径为 `MatrixFormal/` 后接表内模块名改点为斜线并加 `.lean`。原件行、移植行、直接引用的本地常量和实际公理逐项列入 TSV，完整量词可在对应源码行读取。

|范围|研究稿定位|实际覆盖与待办|
|---|---|---|
|01-30 表达式|[degree30/manuscript.tex](../../MultiplicationBudget/degree30/manuscript.tex#L74-L93)|`MultiplicationThirty` 与 `MultiplicationThirtyRel` 给出不截断卷积、35 个参数的六乘法图及跨解释传递。原始线性空间中的六门许可另需 `Degree30Membership`。|
|01-30 区间|[同稿第 94–120 行](../../MultiplicationBudget/degree30/manuscript.tex#L94-L120)|`Degree30Tools`、`Interval`、`IntervalBounds`、`IntervalRoot` 给出严格收缩、外向舍入、双点割线和误差界。区间代表所有实数扰动，不依赖浮点求值。|
|01-30 局部覆盖|[证书](../../MultiplicationBudget/degree30/certificate.json) 与同稿第 94–120 行|`MultiplicationThirtyData`、`MultiplicationThirtyModel`、`MultiplicationThirtyRoot` 将中心和有效坐标代入。此处 `all_near_of_checks` 仍有中心、割线矩阵、校正斜率、行和及残差五个前提。原 Lean 证明使用较宽的整数量界，暂未认领论文中三项更精确的分子。|
|01-D 参数计数|[同稿第 61–72 行](../../MultiplicationBudget/degree30/manuscript.tex#L61-L72)|`MultiplicationPivotCount` 的六步检查仅适用于严格增长路径。`MultiplicationChartDimension` 给出有限个低维多项式像的同次非稠密性。须另证所有高次输出均落在这些参数图中。|
|01-J 雅可比|[degree32/classification.md](../../MultiplicationBudget/degree32/classification.md#lean-verification-of-the-classification)|`MultiplicationChart`、`MultiplicationLocal` 建立一阶变化与严格导数。`MultiplicationRank32Model`、`MultiplicationRank32Coefficients` 将模 101 行列式可逆传递到实开邻域，包含 33 个样点到系数的过渡。三个模逆矩阵及全部 35 个参数的六门许可尚待接入。|

## 从干净目录重建

在完整仓库的本目录下使用 Lean 4.37.1、Git 和 Python 3.10+。使用 Mathlib 固定提交 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` 和与主工程逐字节相同的锁。可用已核对的同版本包目录，或先运行首行取得本地依赖。脚本在新的临时目录构建，仅链接依赖包，原工程无须编译。

~~~sh
lake exe cache get
python3 verify.py
# 已有主工程依赖时可替换上述两行
python3 verify.py --packages ../../StructureCompetition/Lean/.lake/packages --report /tmp/legacy4371-full.json
~~~

Lake 给本地证明库和根模块传入 `--trust=0`。审计模块以相同参数独立编译。在每个本地模块上用 `import all` 读取含私有定义的声明，逐项实际执行 `#print axioms`，核对名称、公理集合和条数。仅允许 `propext`、`Classical.choice`、`Quot.sound`。随后要求 `leanchecker -v` 从各自导入环境重放全部本地模块，含根和审计模块。此步骤没有重新验证整个 Mathlib。脚本检查来源文件中具名定理清单及原件哈希，但不能自行证明两版数学语义等价。

迁移保留原命名空间和命题。采用 Lean 模块系统以公开原导入接口和需要归约的定义。适配了不等式左右加法、求值、连续线性映射求和以及矩阵坐标公式等库接口，私有辅助引理去除未使用的类型类参数。真实数据来源及证书边界以表中所列研究稿和 Git 对象为准。
