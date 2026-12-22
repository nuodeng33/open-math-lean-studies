# 实投影后五个模块的独立复现

**第四关通过。** 复现 [MOMENT-COMPARISON](../../MOMENT-COMPARISON.md) 第 6 节中「每个正精度可行」推出统一幂次费用界所需的实半代数引理。固定研究稿 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。前 16 项的定义对照见[实投影首批](REAL_PROJECTION_BLIND.zh.md)。

## 定理和边界

`Semi.power_bound` 以实数上的谓词 \(P(\epsilon,C)\) 为输入，要求其真实图集半代数，精度上限与费用上限增大都保持可行，且每个 \(\epsilon>0\) 存在实费用 \(C\)。结论为存在 \(D\ge1,\ n\in\mathbb N\)，使每个 \(0<\epsilon\le1\) 都有 \(P(\epsilon,D/\epsilon^n)\)。不要求最小费用达到，不预先要求见证有界，也未声称算出了最小可用指数。该结果直接处理可行性谓词，避开了对最优费用函数另取图集。

1. `Coordinates` 通过基坐标说明有限维实空间上的函数环与普通多项式表达匹配，并把有限个测试的符号表与有限并交条件对应。
2. `AtZero` 先将单实参多项式函数实现为真一元多项式。非零函数对应的多项式可分出零点重数 \(n\)，商在零点非零，由连续性在右侧某邻域给出严格正下界 \(c\)，原函数绝对值遂不小于 \(c\epsilon^n\)。
3. `RootBounds` 将测试拆成以费用为变量的一元多项式，系数为精度的多项式函数。若整体非零，其首项应用前一步，较低项在同一右邻域取界 \(B\)。首项在那里不消失，从而特化保持次数。柯西根界为至多 \((B/c+1)/\epsilon^n\)，实际根严格低于该值，故等于截断值的费用也安全。
4. `Cutoff` 对零多项式单独处理。非零多项式在截断及以上没有实根，介值定理保证符号不变。有限多个测试取常数与指数的最大值，在 \(0<\epsilon\le1\) 可同时控制整张符号表。空表也包含在内。
5. `Growth` 把任意可行费用先增到不低于统一截断，再按相同符号模式退回该截断。较大精度用小区间右端点可行性和单调性补齐。量词为先固定 \(D,n\)，再对全部精度成立。

独立调用取 \(P(\epsilon,C)\iff \epsilon>0\land\epsilon^3 C>1\)。每个正精度的费用下确界都不达到。外部 Lean 证明既用 `Semi.power_bound` 得到幂次上界，也从任意上界反推 \(n\ge3\)，后者代入 \(\epsilon=1/D\)。测试同[二阶矩续批](MOMENT_EXTENSION_BLIND.zh.md)附录合在一个独立文件内，严格编译、核验公理、重放均通过。

## 冷构建结果

本次在新的空项目输出目录重新从 `Signs` 编到 `Quantifiers`，续编 `Coordinates AtZero RootBounds Cutoff Growth`，再接入二阶矩包。所有 21 项均使用单线程 Lean 4.37.1、`--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 和逐项加锁 `leanchecker -v`。重放名称、源文件与锁定版本均比对。全部 21 个源的 138 条具名证明逐条打印公理，全导入得到 249 个不重复常量、197 条定理，其中 234 项依赖三项标准公理，12 项仅 `propext`，1 项仅 `propext`、`Quot.sound`，2 项无公理。新增五源占 17 条具名、30 个常量及 27 条定理。全部 `collectAxioms` 均与 `#print axioms` 一致。

|排序路径 SHA-256|新五项|全部 21 项|
|---|---|---|
|文件名|`6908297c9e304aaad2ffc2ccda6624bdecee41687fbc76bb0a43b6771522c3bb`|`627ef40e037c1e8f8664c3755cd5009dac00927e58fd71e7b59dc7b094b5db5a`|
|以 `StructureCompetition/RealProjection/` 开头|`f108e218a6e93daa14c43bc5669bc393f6e771871bc2ff50346f9b1a00d30485`|`80182f8fd60e2d59876ea08cd06a9b842b66d38384d613def7a8adba078a7240`|

按路径排序后逐行连接小写 SHA-256、两个空格、路径和 LF，再对整份清单求 SHA-256。
