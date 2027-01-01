# 整厚度的延拓和取迹前保留下来的信息

**首读 [47](./47-uniform-extension.zh.md)。** 对任意正维、正余维的光滑不可约子簇，加厚到 $m$ 层时实际延拓的统一充分界由次数平方提高到厚度乘次数平方。[37](./37-sharp-extension.zh.md)在每层都有失败例，达到相同增长级。该结论不涉及一般霍奇输入的存在性。

## 研究记录

| 笔记 | 任务 |
|---|---|
| [39](./39-moving-divisors.zh.md) | 允许包容簇随次数变动的微分消失 |
| [40](./40-singular-section.zh.md) | 非约化或奇异丰沛截面上，二阶线丛仍来自光滑原簇 |
| [41](./41-singular-carrier.zh.md) | 奇异包容簇满足深度条件时，形式提升后取整虚类 |
| [42](./42-thick-koszul.zh.md) | 用 $(m-1)B$ 上的 Koszul 迹处理方程生成次数 |
| [43](./43-transfer.zh.md) | 先保留源，再把限制态射提升到公共零概形 |
| [44](./44-vertical.zh.md) | 两次乘 $f^b$，每次单独控制竖直分量的消耗 |
| [45](./45-hilbert.zh.md) | 全部厚度的 Hilbert 估计和含重数的唯一性 |
| [46](./46-balance.zh.md) | 两份迹的差有过高的零点次数，迫使整份迹相同 |
| [47](./47-uniform-extension.zh.md) | 任意厚度与余维的实际延拓定理 |
| [48](./48-discrete.zh.md) | 另一份完全离散的求和证明 |
| [49](./49-unmarked.zh.md) | 无标记也不能再延一步的固定秩向量丛 |
| [50](./50-zero-obstruction.zh.md) | 两份不同二次障碍空间的维数可分别为零和线性增长 |

## Lean 范围

[ThickProof](./ThickProof/ThickAudit.lean) 含 8 个模块，20 项声明，16 条证明项依赖路径。Lean 4.37.1 单线程，以 --trust=0、警告视为错误重编译，审计只允许三项标准公理，并完成逐模块重放及 leanchecker --fresh。见 [审计记录](./ThickProof/AUDIT.txt) 和 [核验脚本](./ThickProof/verify.py)。

* [ThickSignal](./ThickProof/ThickSignal.lean) 与 [ThickTransfer](./ThickProof/ThickTransfer.lean) 给抽象的比较方块、在一般点再限制的映射及两次竖直损耗。全局同构和局部限制分开输入。Serre 消失、支撑深度和 Ext 理论仍依手证。
* [ThickUpper](./ThickProof/ThickUpper.lean)、[ThickLower](./ThickProof/ThickLower.lean) 与 [ThickMass](./ThickProof/ThickMass.lean) 从具体二项式上下和式出发，证明第 48 份的离散计数和 $Sd<2e$。几何给出的两端 Hilbert 界作为输入。
* [ThickWinner](./ThickProof/ThickWinner.lean) 在一般点的代数信号与 Hilbert 界同时成立时，选出唯一保留信号的分量。另核了竖直长度界的数值步骤。
* [ThickBalance](./ThickProof/ThickBalance.lean) 从次数预算推出高阶零点超过可用次数，并在给定截断和非零除子界时迫使两份类相同。没有把几何消失或全局比较本身作为 Lean 已证结论。

~~~text
python verify.py --packages path/to/.lake/packages
~~~

[DegreeProof](./DegreeProof/DegreeAudit.lean) 的 8 个模块和另外的 26 项声明独立于本包。两个包共同覆盖的是手证中的若干代数、范畴及计数步骤。没有将延拓几何、K 理论或霍奇猜想计作端到端形式化结果。
