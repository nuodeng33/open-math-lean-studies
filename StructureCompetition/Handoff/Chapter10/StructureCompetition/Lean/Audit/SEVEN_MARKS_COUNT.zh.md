# 第十章七个候选标记与二十一对

研究提交 `9cb4492429ef0e7cd4545874d4c7b2ac36c991f2` 的 `MultiplicationBudget/general-degree/SEVEN-MARK-BOUND-CHECK.md` 第 1、2 节与 `SEVEN-MARK-MAX.md` 第 1 节。入口为 `StructureCompetition.SevenMarks.Count`。

## 计数对象

在同一弱点固定全部前缀、末两因子与最终读出。前缀仅保留 h 非零假设。有限位置的平方根用首个非零坐标取正的约定去掉两臂互换。无穷处使用倒数图的分差，保留移动位置的一阶项。`Curve.markings` 记录所有这样得到的标记，允许同一位置有多个标记。`Curve.usable` 还要求固定弱点时，包括位置在内的竖直微分核为零。

## 两种有限性

`Curve.marking_bound` 假设全部标记有限，证明总数至多七。它与[位置计数](SEVEN_MARKS_POSITIONS.zh.md)有区别。重复纤维要按多项式根重数记账。三项必要检验全部恒等消失时，有限位置迫使它们落在退化轴上，改用另一组次数界。

`Curve.usable_finite` 和 `Curve.usable_bound` 允许全部标记或位置无穷。对任意有限候选列表，正平方的可移动支路给出非零竖直核，其余支路由重根记账。若可用标记无穷便能取出八个，与有限列表定理矛盾。`Curve.pair_bound` 在可用标记的二元子集中再要求投影不重合，总数至多二十一。此处尚未要求整个目标映射满秩。

## 复核

Windows Lean 4.37.1 严格编译 34 个模块，以 `LeanChecker.replayFromImports` 按精确模块名重放。对 407 项声明逐项 `#print axioms`，其中 154 项具名证明，仅见三个标准公理的子集。模块名到 LF 源码 SHA-256 的排序紧凑 JSON 摘要为 `7a55dd5b567fc6119242bc2fd8f73fc0af0e20100fafef59ce124d99da1f9d6b`，私有逐声明记录摘要为 `aa04a34e3ff449298d63bc6b89d9a19478fb5da730fd24b912b5a2e3175558ee`。
