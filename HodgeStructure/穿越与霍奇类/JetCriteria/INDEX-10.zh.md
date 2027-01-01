# 一整类曲面的代数 K3 伙伴与各自全部自积

**这一组的主要结论在[第 114 份](./114-degree-two-six.zh.md)。** 对 $p_g=q=2,\ K^2=6$ 且阿尔巴内塞映射次数二的任意光滑极小复射影一般型曲面，手证给出代数 K3 伙伴，并证明它的每个自积在所有余维的有理霍奇猜想。特别允许特殊极化、额外结点与皮卡数跳跃。没有把其它阿尔巴内塞次数或一般霍奇猜想列为已证。

| 笔记 | 内容 |
|---|---|
| [98](./98-gaussian-pencil.zh.md) | 同一张高斯阿贝尔曲面上的移动铅笔与扭曲 |
| [99](./99-moving-k3.zh.md) | 两轮有限商和属一相对 Jacobian 给出 K3 |
| [100](./100-two-hyperbolic.zh.md) | 整条铅笔的实际椭圆纤维计算与双曲平面 |
| [101](./101-moving-products.zh.md) | 由有理等距嵌入和 Buskin 得到参数间的任意混合积 |
| [102](./102-moving-splits.zh.md) | 原曲面上实际的负号除子 |
| [103](./103-last-root.zh.md) | 额外的 $q=3$ 根及高斯铅笔全部二阶基变换 |
| [104](./104-dual-pencil.zh.md) | 任意非积型极化上的对偶等源和四重分支分类 |
| [105](./105-half-fibre.zh.md) | 半纤维根由相对 Jacobian 上的第二份反演选出新方向 |
| [106](./106-two-halves.zh.md) | 两份半纤维作分支时，平展提升后强制出现属二商 |
| [107](./107-metric-transfer.zh.md) | 两条路径的交型倍率及进入阿贝尔曲面的代数对应 |
| [108](./108-simple-pencil.zh.md) | 剩余十二根的三条结点轨道及六个超椭圆成员 |
| [109](./109-prym-surface.zh.md) | 属二 Prym 曲面族与实际相对除子对应 |
| [110](./110-split-prym.zh.md) | 三个分裂极限的两椭圆因子及其惯性 |
| [111](./111-genus-two-budget.zh.md) | 下界 $-4+3\cdot6+10+2=26$ 强迫属二曲面恰收缩两次成为 K3 |
| [112](./112-all-branches.zh.md) | 检查所有余下的分支和交型 |
| [113](./113-good-abelian-limit.zh.md) | 用标定除子与一次上的外平方保证源好约化，再专门化实际对应 |
| [114](./114-degree-two-six.zh.md) | 整个给定数值范围，及使用 Moonen–Zarhin 处理每张面的任意幂 |

第 98–103 份是先独立处理的特殊铅笔。在高斯例族获得的任意参数间混合结论较强。第 104–114 份的证明不依赖高斯特征表，属一 Jacobian 传递的技术说明引用了第 99 份第三节。

## 实际形式化范围

[PrymProof](./PrymProof/AUDIT.txt) 在 Lean 4.37.1 单线程下以零信任重编六个模块，通过十六条声明的标准三公理检查、十三条证明项依赖、逐模块及 fresh 总入口回放。峰值提交内存 2297 MiB。

* [PrymLift](./PrymProof/PrymLift.lean) 核验第 106 份两侧相反时的不动点计数与属数。[PrymSplit](./PrymProof/PrymSplit.lean) 核验第 110 份四陪集、二阶字符及两张属一商的计数。
* [PrymEuler](./PrymProof/PrymEuler.lean)、[PrymBlow](./PrymProof/PrymBlow.lean) 与 [PrymCounts](./PrymProof/PrymCounts.lean) 接受局部解消公式、结点轨道、正交数及 Noether、伴随数值关系为输入，证明三个任意平滑阶数至少给出二十六的总 Euler 数，同时强制三个阶数均为一、其它贡献不再增加、收缩交数清单恰为两份一，以及极小典范平方为零。

这些模块尚未形式化产生上述前提的代数几何或最后的代数对应，不能作为整个曲面定理的端到端 Lean 核验。
