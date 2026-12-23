# 第七章　最后一次细化改变覆盖代价的半代数实例

核对研究树 `9cb4492429ef0e7cd4545874d4c7b2ac36c991f2` 的 `StructureCompetition/STABLE-CORE.md` §2 定理 2。原稿 SHA-256 为 `5b245921b44641a36413199cb860709a4cd4aef07d255ff4a1f9df4e778806c7`。入口 `StructureCompetition.Intrinsic.SharpProjection`，主定理 `StructureCompetition.Intrinsic.sharp_projection`。

原构造见 `StableCore.SharpnessStepA` 和 `StableCore.Sharpness`。它们已给出实际集合、投影、连通性、适当性、满射性和球面代价。本批补齐同一个源集合的半代数性、线性投影及图，并给出一维情形的完整细化陈述。

## 参数、拓扑与半代数性

`Auxiliary` 为递归辅助坐标给出实有限维赋范空间结构。`aux_metric` 逐层证明诱导度量与构造采用的积度量相等，使原有连通性和适当性可用于该同一源。`ClosedBalls` 处理欧氏距离的平方和以及积距离的最大值，未把积度量换成另一种范数。`Infimum` 通过下界的全称量词刻画到非空集合的距离，再用所有下界的最大者表达截断距离图。所需实量词消去来自 `RealProjection`。`StepGraphs` 递归构造正负截断距离图，每步以已有标记点保证非空。

`Wedge` 中每个扇区由线性不等式及半径三分之一闭球定义，角度固定后的正弦和余弦均为实常数。复制体的附加标签是点到标记点的真实距离乘指定坐标向量。存在一个实数满足距离图与标签等式，恰好等价于位于该复制体。有限并给出 `sharp_semi`。

## 完整结论

`Coverage` 对每个 \(j<d\) 给出一个细化后仍能以闭输出覆盖单位球面的连通分量。第 \(d\) 步、稳定核心和鲁棒开放域的代价均在 \(1\le k<r\) 时严格为正，在 \(k=r\) 时为零。`first_coverage` 用原集合连通性补出 \(d=1\) 时第零步覆盖，再用第一次细化等于稳定核心给出终值。`sharp_projection` 对 \(d\ge2,r\ge2\) 和 \(d=1,r=2\) 两种范围统一给出有限维实环境、闭连通半代数子集、线性投影、半代数图和上述代价。

七份新增源，24 条具名证明。按文件名排序的逐源 SHA-256 清单摘要为 `e667a4f0f6458772c47c9694b032427b1419ec5e977100fc1329ebf09b89f8bb`。Lean 4.37.1 信任级别零、警告作错、关闭两种隐式变量选项，每源严格编译并逐个执行 `leanchecker -v`。所有具名证明的公理均为 `propext`、`Classical.choice`、`Quot.sound` 的子集。此记录涵盖作者核查，独立审查及全书干净重建另记。适当表示的一般存在性与同伦等价属于 `PROPER-CORE.md`，不由本例推出。
