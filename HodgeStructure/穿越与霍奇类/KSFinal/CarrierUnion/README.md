# 一条椭圆曲线上的全部任务精确实现

对任意有限个不含零的向上封闭预算集，在同一个阿贝尔簇同一次中间上同调中可取一批秩二目标，来源全部是相同维数的光滑有理簇。原先给出的预算集，同时精确刻画任意 Hodge 态射能否到达、能否通过一对实际代数对应在中间次数劈出。所有混合幂还都有普通和广义有理霍奇结论。

1. [定理与量词](./01-theorem.md)
2. [三阶椭圆商、爆破、收缩及回程](./02-geometry.md)
3. [每种遗漏情形各配一枚素数](./03-union.md)
4. [全部混合幂的支撑](./04-support.md)
5. [极小费用的锐界与线性加权遗漏](./05-bounds.md)

不假设一般 CM 霍奇猜想。几何起点是 [Cynk–Hulek 的三阶构造](https://www.math.uni-bielefeld.de/~vial/cynk-hulek-calabi-yau.pdf#page=5)。整数编码需要很大的维数。本题只问有限存在性。该结论没有为任意未知 Hodge 类证明代数性。

## Lean 已核验部分

* [素数](./KSFinalCuPrimes.lean)、[任意有符号和必须使用一整行](./KSFinalCuRows.lean)、[按颜色计数](./KSFinalCuCost.lean)、[任意向量](./KSFinalCuVectors.lean)及 [Dickson 引理](./KSFinalCuUpward.lean)构造全部输入表。
* [单份使用](./KSFinalCuUse.lean)、[净系数与实际份数等价](./KSFinalCuNet.lean)及[同时存在定理](./KSFinalCuAll.lean)验证从任意输入向上封闭集得到有限正整数菜单，所有整数均为四的倍数，全部预算上有精确等价。
* [缩短一步](./KSFinalCuShave.lean)与[最大长度](./KSFinalCuBound.lean)给出一维整数费用上界。[极小前沿](./KSFinalCuFrontier.lean)核验一族任意多点的非支撑现象。

代数几何实现仍为手证。Lean 定理从整数选择的实际逐份规则开始。运行 `python verify.py --packages /path/to/.lake/packages`。Lean 4.37.1，`--trust=0 -j1 -DwarningAsError=true`，另作 `leanchecker --fresh`。参见[公理清单](./KSFinalCarrierUnionCheck.lean)、[证明项路径](./PATHS.txt)和[回放记录](./verified.txt)。
