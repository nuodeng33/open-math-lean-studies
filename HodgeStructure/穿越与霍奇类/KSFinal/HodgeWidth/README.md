# 只用一次权判断所有幂的最低发生次数

给定一个复阿贝尔簇，取一次上同调的权，在其 Hodge 圆的全部系数共轭与 Weyl 共轭上求值。每份读数只有正一或负一。在这些坐标里比较两块多面体。

* $P$ 是实际一次权的凸包。
* $Q$ 是它们的有理张成空间与坐标立方体的交。

**定理。** $P=Q$ 等价于每一个幂的每一份有理不可约 Hodge 结构经过最大有效 Tate 扭转后都能在原簇的一个幂中出现。这还等价于全体幂上的最低发生次数与 Hodge 级差之差有统一上界。如果失败，就有一条固定整权射线的损失至少线性增长。

1. [定义及精确判据](./01-polytope.md)
2. [饱和坐标的共同见证与最高权路径](./02-path.md)
3. [线性缺口、最终周期及一次有限检验](./03-gap.md)
4. [完整 Kuga–Satake 簇的全体幂](./04-spin.md)
5. [先行文献和范围](./05-scope.md)

完整偶 Clifford 构造自动通过此判据。因此其所有幂的普通有理霍奇结论足以给出所有幂的有理广义霍奇支撑。这是从普通到广义的传递，普通结论仍需几何输入。对于任意阿贝尔簇，判据不通过也不排除换用其他阿贝尔簇或一般射影来源。

## Lean 范围

* [真实有理凸包](./KSFinalHwFace.lean)、[逐步选择](./KSFinalHwPeel.lean)、[分母清除](./KSFinalHwClear.lean)和[等价](./KSFinalHwCriterion.lean)直接处理有限符号字母及其在 $\mathbb Q$ 上的凸包。
* [根串](./KSFinalHwChamber.lean)、[主导路径](./KSFinalHwPaths.lean)、[反射约化](./KSFinalHwWeyl.lean)从给出的轴反射与根串条件推出带路径要求的等价。
* [重数](./KSFinalHwCount.lean)、[Dickson 极小元](./KSFinalHwRay.lean)、[线性下界](./KSFinalHwGap.lean)和[周期](./KSFinalHwPeriod.lean)处理任意有限字母的倍数问题。
* [完整立方体](./KSFinalHwCube.lean)直接产生满足预算与奇偶要求的整分拆和主导路径。

从 Hodge 群到这些字母、从路径到不可约表示、几何代数性与支撑、有限顶点检测的行列式界仍为手证。一般有理霍奇猜想没有由此证明。

回放使用 Lean 4.37.1，执行 `python verify.py --packages /path/to/.lake/packages`。共 14 个本地模块，审计 90 条声明和 53 条证明项路径。见[公理清单](./KSFinalHodgeWidthCheck.lean)、[证明路径](./PATHS.txt)、[回放记录](./verified.txt)。选项为 `--trust=0 -j1 -DwarningAsError=true`，另执行了 `leanchecker --fresh`。
