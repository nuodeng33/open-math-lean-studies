# 有理输入的精确可执行菜单

研究稿为 084c682fdabdd61b3dacb44b6bfecb195a22f322 的 [CUBIC-MENUS §§2–3](../../CUBIC-MENUS.md#3-exact-local-implementation)。全部声明以前缀 `StructureCompetition.CubicArithmetic.` 导出。下方实现与[最短菜单算法](ALGORITHM.zh.md) 的实际比较接口及有限矩阵问题相连。

|编号|内容及范围|Lean 入口|
|---|---|---|
|08-AR-1|递归按一个平方根拆成 A+B√d。异号时比较两个平方，d≥0。每次递归减少一个根，允许 d 为零、重复根及相关平方类。|[Radicals](../StructureCompetition/CubicArithmetic/Radicals.lean) 中的 `nonnegative_iff`、`testSum_correct`、`cancellation_test`。|
|08-AR-2|固定指数 1 或 2，b、w 有理。单项质量化为一个有理数或有理数加有理系数平方根。包括搜索绑定段时两侧各两项的比较。|[MassOracle](../StructureCompetition/CubicArithmetic/MassOracle.lean) 的 `massOne_eval`、`massTwo_eval` 以及 `oracleOne_correct`、`oracleTwo_correct`。|
|08-AR-3|零容差按有理上取整公式取右端点。有正容差时，尾递归搜索的提前退出与已证明的数学停止条件一致。|[Solve](../StructureCompetition/CubicArithmetic/Solve.lean) 的 `rationalCap_correct`、`exactCuts_finset`、`walk_eq`、`positiveMenu_eq`。|
|08-AR-4|对正整数阶 n 和预算 j、正有理 b、非负有理 w，返回的计数严格递增。返回成功等价于 Schatten 单位球或球面上的原三次模型最优误差不超过 w。成功时给出达到要求的菜单，且任意更小正预算均不够。每个正 b 有正参数 a 满足 b=2a³。|[Correctness](../StructureCompetition/CubicArithmetic/Correctness.lean) 的 `solve_matches`、`solve_game`、`height_has_parameter`。|
|08-AR-5|指数为 2 时端点或间隙的质量等号化为二次方程，限定非负根且保留判别式。一般固定有理指数下，非负代数 b、w 的全部质量比较对象仍为实代数数。|[Algebraic](../StructureCompetition/CubicArithmetic/Algebraic.lean) 的 `quadratic_endpoint`、`quadratic_gap`、`algebraic_signCost`、`algebraic_pair_cost`。|

## 运行

在 StructureCompetition/Lean 内使用锁定工具链，先构建，参数依次为阶数、指数、高度、容差、可选预算。用自然数或分数表示高度和容差。

```sh
lake build
lake env lean --run StructureCompetition/CubicArithmetic/Driver.lean 4000 2 1/64 1/100
python3 -B check_cubic_lean.py
```

上例返回 `448 984 1552 2132 2709 3266 3777`。追加预算 6 会返回 `none`。证明从类型化输入开始，解析和格式化另作回归测试。Lean 默认采用递归平方消元。新增 `--dyadic` 采用原 Python 中的平方类合并及细化区间。程序的正确性不依赖两个独立实现的运行结果一致。这里没有验证 Python 解释器语义或代数数一般位复杂度。

[交叉检查](../check_cubic_lean.py) 同时复核原有 Python 解法、穷举最短路径和两个可执行 Lean 算法，覆盖 600 个小规模游戏、5,100 个端点、27,800 条边及 1,200 条预算限制。另测 6 个大规模/边界例子和固定边 (0,5) 上 14/33 的等号及上下各 10⁻¹⁸。见[逐例输出摘要](CUBIC_EXACT.json)。标准内核证据见[审计入口](AxiomsCubicArithmetic.lean)，独立数学核对见[复审](GRID_ARITHMETIC_REFEREE.zh.md)，[第四关独立重建](DYADIC_BLIND.zh.md) 已通过。

## 08-AR-6 至 08-AR-9 · 按原稿方法判号

固定版本为 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [CUBIC-MENUS §3](../../CUBIC-MENUS.md#L167-L177) 和 [cubic_menu.py](../../cubic_menu.py#L14-L48)，后者的 Git blob 为 `0da358b6d4dc2518707ee2b2dbb64cc871c861f6`。以下声明均位于 `StructureCompetition.CubicArithmetic`。

- **08-AR-6**　[SquareClasses](../StructureCompetition/CubicArithmetic/SquareClasses.lean) 和 [IntegerRoots](../StructureCompetition/CubicArithmetic/IntegerRoots.lean) 用 Galois 作用下的符号字符与 Dedekind 线性无关性证明 `classes_independent`。任意有限族正整数，若任意两项的乘积都不是平方数，实平方根在有理数上就线性无关。无须假定各项的平方类在乘法群中线性无关。
- **08-AR-7**　[Grouping](../StructureCompetition/CubicArithmetic/Grouping.lean) 和 [Clear](../StructureCompetition/CubicArithmetic/Clear.lean) 对任意有理系数及自然数被开方数列表证明 `DyadicTest.group_correct`、`group_zero`、`prepare_value`。忽略零项，首次出现的代表即便系数变为零也保留。乘积开方的整数检验无需素因子分解。清分时只乘以正的最小公倍数。自然数 0 也允许作为被开方数，其项先删除。
- **08-AR-8**　[GridBounds](../StructureCompetition/CubicArithmetic/GridBounds.lean) 给出带符号端点，平方数的额外宽度为零。整数区间宽度不超过清分后各系数绝对值之和。[DyadicLoop](../StructureCompetition/CubicArithmetic/DyadicLoop.lean) 从 16 位开始每轮翻倍。`eventually_separated` 证明非零时最终严格分离，非构造选出的上界只用于递归良基证明，执行时不需要该值。[RadicalSign](../StructureCompetition/CubicArithmetic/RadicalSign.lean) 的 `DyadicTest.sign_correct` 对所有列表给出正、负、零三种结果。
- **08-AR-9**　[DyadicOracle](../StructureCompetition/CubicArithmetic/DyadicOracle.lean) 的 `same_test`、`same_oracle` 和 `same_solve` 给出两套算法的函数相等，覆盖菜单本身。`dyadic_game` 将判号接到 Schatten 指数 1、2、正维数、正预算、正实 a、正有理 b=2a³、非负有理容差和夹在球面与闭球间的紧测试集。成功时给出严格递增的最短切分清单，失败时该预算不足。

~~~sh
lake env lean --trust=0 --run StructureCompetition/CubicArithmetic/Driver.lean --dyadic 4000 2 1/64 1/100
~~~

本轮 [76 条公理打印](AxiomsCubicArithmetic.lean) 通过，含该子目录原有结果。独立语义核对和 Pell 近相消见[复核记录](DYADIC_REFEREE.zh.md)。
