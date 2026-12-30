# 固定曲线的剩余辛商和三个 Prym 塔的有限检查

对应[数学手证](../ResidualPrym/README.md)。本包独立于其他 Lean 包，只用 Lean 4.37.1。运行 `python verify.py`。脚本以临时目录重编译，逐项使用 `--trust=0 -j1 -DwarningAsError=true`，限制命名声明的公理至标准三项的子集，核查证明项引用路径，并执行本地模块回放与 `leanchecker --fresh`。本次输出见 [AUDIT.txt](./AUDIT.txt)。可选的 Windows 本机内存门控变量为 `PRYM_LIE_LOCAL_GUARD=1`。

| 模块 | 已核范围 |
|---|---|
| [Surface](./PrymLie/Surface.lean) | 交换子的交叉同态值、关系的剩余配对、单位根参数一次项 |
| [Shear](./PrymLie/Shear.lean) | 非交换环中剪切共轭、双括号、根系数相容时的权向量 |
| [Correct](./PrymLie/Correct.lean) | 在明确的中心平移及变号条件下消去误差，区分邻近特征用的四坐标辛剪切 |
| [Trace](./PrymLie/Trace.lean) | 平方零参数下一次射影迹差，未知一次项抵消及非零条件 |
| [Fields](./PrymLie/Fields.lean) | 七、十一两处的二次特征和、扩域上的范数计数、由此得到的三个非零整数余数 |
| [Add](./PrymLie/Add.lean) | 九行属二加法表所需的有限值、模二次式的余式、$U_{40}\ne U_{20}$，以及总阶、两次不消失对候选阶的整除约束 |
| [Quartic](./PrymLie/Quartic.lean) | 两处四次代换、判别式的有限点值、节点二次式及余式，合并有限域数值和阶约束 |
| [Audit](./PrymLie/Audit.lean) | 71 个命名声明的逐项公理检查 |

[PATHS.txt](./PATHS.txt) 只读检查 15 条证明项引用关系。它检查具体引用，不能把所引合取中每个分量都解释为数学上必要。有限值核算使用 `decide +kernel`。解释次数不超过四或六的多项式如何由五或七个值唯一确定、点值公式为何等于点数、加法表如何对应 Jacobian 的运算，仍属数学手证。尤其 `sylow` 以实际类阶不整除 $60,36$ 为前提，前者在手证中由 $40D_0\ne-20D_0$ 得到。

包内没有将一般曲线群、完整 Lie 分类、Hodge–Tate 比较、Picard–Lefschetz、代数循环或三个无限塔的结论形式化。
