# 第十章两个有理弱点的精确位置数和候选对数

研究提交 `9cb4492429ef0e7cd4545874d4c7b2ac36c991f2` 的 `MultiplicationBudget/general-degree/SEVEN-MARK-MAX.md` 第 2 节。入口为 `StructureCompetition.SevenMarks.VerticalSharp`。

`Example.sample` 给出两组实际参数。原文三个旧读出按 T、H、L、X²、X、1 排列，Lean 的旧坐标取 0、1、2、4、8、12 次系数。`oldPart_exact` 与 `readouts` 在普通多项式上证明换基往返，包含 L 中的二次和一次项贡献。两组上、下因子的平方行分别从常数和线性系数恢复，`row_eq` 逐项验证整个二次行向量。

`Example.sharp` 通过[七个实根](SEVEN_MARKS_ROOTS.zh.md)、正平方恢复和投影总数上界，得到两个首一的 44 次输出，各自恰有七个实际位置。任意两个不同位置都给出从 1 和 X 起步、恰七个乘积的真程序，读出该例的同一输出。

`simple_of_seven` 证明七个根全为单根。若某根为重根，除去一次因子后次数至多六，却仍包含全部七个根。`Curve.regular_simple` 先用判别式导数和极化恒等式排除位置变化，再由六行的微分和第一交叉项非零排除臂方向的核。`Example.exact_vertical` 证明两个例子的可用标记恰为七个，二元候选集恰为二十一。这里的可用性是固定弱点的竖直核检验，全 43 维目标微分的可逆性需要另外核验。

Windows Lean 4.37.1 严格编译和逐模块重放本组 39 个模块。499 项声明、179 项具名证明，全部执行 `#print axioms`，仅见三个标准公理的子集。模块名到 LF 源码 SHA-256 的排序紧凑 JSON 摘要为 `57e42d281f6b710063df1c6bccb7ff02bbae8dce1c142b1e9678b1d413ef98b5`，私有逐声明记录摘要为 `917cb4664711ceaf26fbed318eaed21a0bbd7a5a9ee1a4fc2951e63ef7e8a418`。
