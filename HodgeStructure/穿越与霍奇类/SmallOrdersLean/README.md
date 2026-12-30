# 小阶四点覆盖的共同有符号目标 · Lean 4.37.1

配套[任意有限阿贝尔群的低阶判定](../SmallOrders/README.md)。只用 Lean 自带的 Init。各模数组、几何转换与不需要计算的其他小阶均见前页。

## 正式证明的含义

* [Rules](./SmallCover/Rules.lean) 中，Row 存模数和四个指数，table 由前三项补总和，valid 检查正序非零及本原性。axis 是所选模数组的测试模数 $L$。tests 精确取 $0\le t<L/2$ 的全部单位。value 是四个剩余数之和除以模数，等于 $2+\mu(t)$。active 要求同时有值等于二和不等于二。等绝对值必有同样的 key，因为 key 只读取各位置是否为二。
* permitted 按四种情况验证证书。编号零不动。一是从 $X$ 到 $Z$，二是从 $Z$ 到 $X$，三是经换序从 $X$ 到另一份 $X$。same 逐一检查源表中各项在候选表中出现的次数，源和候选都长四，因而给出完全相同的无序表。ok 要求 $D$ 为单位，此时 $\gcd(M,D+B,2D)$ 由 $D+B$ 的奇偶性决定。所有域内指标都用非负整数余数表示。
* [Witnesses](./SmallCover/Witnesses.lean) 列出 54 份有符号目标与 86 个非恒等选择。它们来自整数搜索，仅是候选数据。任何一处数据使所验条件不成立时，后续的核验不会通过。certified 实际计算新表，要求目标模数大于一且整除 $L$，验证其完整半区签名与公共目标相同至统一反号。
* [Orders](./SmallCover/Orders.lean) 对 11 个模数各自按三个索引小于模数的全部情况验证。order5 至 order20 的各选定端点由内核归约，live 将整表结果用于任一合法且 active 的输入。此处未把 Python 搜索器当成可信程序。
* [Align](./SmallCover/Align.lean) 的 align 给任意两张同组同 key 表的共同有符号目标。align_finite 直接给任意指标族的共同目标，实际无需限制该指标族有限。输出中的 Arrives 显式要求 permitted、输出模数整除条件和完整带号序列相同至整体反号。

## 复核

执行 `python verify.py`。脚本检查 Lean 版本与提交，临时目录重编、审计全部列名声明的公理、检查端点证明项对低阶内核证明的依赖路径，并执行本地模块回放与 `leanchecker --fresh`。PATHS.txt 是单独执行的只读观察器，数学文件不依赖它。

此处验证的是一个有限的转换系统。将其中的 permitted 规则实现为曲面上的代数对应、将实际 Hodge 片约化到签名检查及恢复代数循环仍靠主卷手证。
