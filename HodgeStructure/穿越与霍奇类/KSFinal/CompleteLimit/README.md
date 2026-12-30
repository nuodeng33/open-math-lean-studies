# 完全交的整消失格、支撑与整霍奇商

固定任意光滑复射影簇 $X$，再取相对于它非常一般、多次数和至少为环境维数加一的光滑完全交 $Y$。本组是研究手证及精确的代数内核，不是一般霍奇猜想的证明。几何论证仍需独立复核，不作首创性主张。

**主要结论**见[整支撑原理](./04-support.md)及[环境读数](./05-ambient.md)。沿整消失同调的全部读数，其支撑层与原簇完全一致，即使带扭结也成立。中低次数的环境类通过平滑特化到含线性空间的纤维实现整数读数。对曲线和曲面得到各层的等式，对高维未断言所有高次整生成元均可实现。

* [仿射构造](./01-torus.md)以坐标分组给出缩小的实环面和正实消失球，交数为一。[扰动](./02-perturb.md)说明如何避开无穷远奇点。
* [整消失格](./03-lattice.md)核查一份环面的全部单值轨道为何整生成，不以有理不可约性略过格指数。
* [整霍奇缺失](./06-defect.md)给出与非常一般完全交曲面相乘时的精确公式，包括 Enriques 曲面与非常一般四次 K3 乘积上的 21 份二阶缺失。[独立积](./07-count.md)给出增长规律。所有示例中的整系数现象都不推出有理霍奇反例。
* [准极化 Kummer 的原始环面](./08-kummer.md)和[整标记传递](./09-marking.md)给另一条独立手证，将曲面结论扩到所有原始极化正偶次数的非常一般 K3，含二次 K3。需独立核查这里的模叠和整格步骤。
* [K3 上的三份共同有效载体](./10-effective.md)使用 Kummer 椭圆纤维读出极化系数，既无次数损失也没有负重数。

## Lean 范围

十个本地模块含一个审计模块，Lean 4.37.1，固定 mathlib，单线程零信任。可运行 python verify.py --packages PATH，令 PATH 为对应依赖的 .lake/packages 目录。[验证脚本](./verify.py)、[证明路径](./PATHS.txt)及[回放记录](./verified.txt)可直接查看。

* [Pair](./KSFinalCiPair.lean) 输入一个带符号不变整配对、Picard–Lefschetz 局部公式、环面自交零、交数一，以及环面在球的轨道整生成空间内。自这些输入证明反方向的整生成。[Read](./KSFinalCiRead.lean)对任意阿贝尔群作读数传递。
* [Bank](./KSFinalCiBank.lean)、[Invariant](./KSFinalCiInvariant.lean)及[Outcome](./KSFinalCiOutcome.lean)实际构造有限轨道的 Gram 形式，证明每份有限轨道整泛函必在消失格上为零。
* [Finite](./KSFinalCiFinite.lean)、[Torsion](./KSFinalCiTorsion.lean)和[Recover](./KSFinalCiRecover.lean)说明有限检验、剩余子群与有限轨道的关系。[Projection](./KSFinalCiProjection.lean)给出消失格为直和因子且环境商作用平凡时的精确商同构。42 个具名声明、54 条实际证明路径由脚本核查。
* 未将复完全交、环面相交、Lefschetz 柄分解、整上同调、支撑及 Hodge 轨道在 Lean 中建模。第六至十份的几何应用、计数、Kummer 与极化 K3 的标记部分仍是手证。
