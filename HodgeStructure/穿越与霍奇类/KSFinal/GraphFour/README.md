# 固定四维时的代数对应与共同劈出

[总定理](./01-four.md)把任意有限批、不含零的向上封闭预算集同时装进有理四维簇的中间上同调。所有目标秩四、Hodge 数相同。第一次非零 Hodge 态射恰在第一次能由真实代数对应劈出时发生，允许任意来源次数也不能提前。对光滑有理来源，四是能实现任意这种规律的最小共同维数上界。

| 位置 | 结果 |
|---|---|
| [曲面和四维爆破](./02-carriers.md) | 把任意有限图的各边放成中间直和项，只用两两不同源的无复乘椭圆曲线 |
| [路径与代数对应](./03-paths.md) | 逐项直和取预算交集，外张量积取预算 Minkowski 和 |
| [全部混合幂](./04-powers.md) | 用椭圆曲线配对、插入和分裂给出普通及广义有理霍奇结论 |
| [实例](./05-examples.md) | 完全相同的 Hodge 数仍允许任意长的差距 |
| [重数](./06-multiplicity.md) | 任意顶点权与任意拷贝数，精确的同时劈出容量 |
| [张量幂](./07-powers.md) | 距离 $d\ge2$ 时完整张量的费用为 $2k+(d-2)(k\bmod 2)$，首次 $d$ 份、平方四份 |
| [四叶星](./08-stars.md) | 只看最高权可把共同劈出容量高估指数倍，所需额外预算趋于无穷 |

## 核验

Lean 4.37.1，保留相邻 CarrierUnion 目录，运行 `python verify.py --packages /path/to/.lake/packages`，采用 `--trust=0 -j1 -DwarningAsError=true` 和 `leanchecker --fresh`。参见[公理清单](./KSFinalGraphFourCheck.lean)、[证明项路径](./PATHS.txt)和[回放记录](./verified.txt)。

1. [路径构造](./KSFinalGfWalk.lean)、[切口](./KSFinalGfCut.lean)、[奇偶边界](./KSFinalGfTest.lean)、[抽出整行](./KSFinalGfSelect.lean)、[拼接](./KSFinalGfBuild.lean)和[全部预算](./KSFinalGfBudget.lean)验证有限图及给定任意多项任务时的上下界。使用 [CarrierUnion 的极小预算](../CarrierUnion/KSFinalCuUpward.lean)。
2. [线性作用](./KSFinalGfSigns.lean)从非零有理矩阵与逐顶点符号的交织推出割条件。[收缩](./KSFinalGfContract.lean)在任意多对二维槽上验证收缩与归一化插入为线性映射且复合为单位。
3. [链](./KSFinalGfPowers.lean)核验次数公式和只多一份时的刚性。[重数](./KSFinalGfCounts.lean)从二维 Clebsch–Gordan 递推得到出现判据。[右逆](./KSFinalGfShared.lean)核验有理重数空间上的共同线性劈出。[四叶星](./KSFinalGfStars.lean)证明共同容量与最高权容量的指数比值，含 $72,48,49,34080$ 的具体检验。[差距](./KSFinalGfGap.lean)核验给定上界后强制任意大预算差的整数估计。

真实 Hodge 群、几何装配、代数对应、计数公式的几何来源与最后的渐近等价仍为手证。本组没有给出一般霍奇猜想的证明。
