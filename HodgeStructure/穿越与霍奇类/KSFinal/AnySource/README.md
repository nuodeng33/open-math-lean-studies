# 未假设阿贝尔型的目标怎样寻找全部阿贝尔来源

给定任意有限族纯可极化有理 Hodge 结构，存在一件复阿贝尔簇 $C$。对于每个张量目标的不可约分量及其每个 Tate 扭转，若它能够在任意复阿贝尔簇的 $m$ 次上同调中发生，那么同一份 $C$ 的 $m$ 次幂就能在相同次数提供它。允许把 $H^1(C)$ 一起加入原始输入。可一次处理固定有限批光滑复射影簇的全部幂。

1. [从任意整权资料得到一次字母](./01-arbitrary.md)。对整余根的要求，在最大根指数大于二的位置精确变成相等约束。
2. [实际辅助簇和任意外部来源的比较](./02-supply.md)。原始输入只用来计算联合群，不能混入辅助簇的一次空间。
3. [最高权倍数、共同分母和有限几何检验](./03-lattice.md)。在可发生的倍数上，最低次数最终逐余数类仿射，斜率相同。

## 已核验的界线

* [根对](./KSFinalAsRoots.lean)验证最大正偶读数上的整性等价及零、一界。[字母](./KSFinalAsLetters.lean)对允许任意原始整数表的多个系统同时回取。
* [余根](./KSFinalAsRead.lean)与[反射](./KSFinalAsMirror.lean)从原始表上的等式、分块和反射封闭性构造完整的主导室输入，继而调用[主导路径](../HodgeWidth/KSFinalHwPaths.lean)。
* [分母](./KSFinalAsDenominator.lean)验证可达到倍数的整除律。[全体来源](./KSFinalAsAbsolute.lean)证明射线上的次数定律及同一份有限要求检验。

在保留相邻 HodgeWidth 和 UniversalSource 两目录的条件下运行 `python verify.py --packages /path/to/.lake/packages`。Lean 4.37.1，`--trust=0 -j1 -DwarningAsError=true`，另作 `leanchecker --fresh`。见[公理清单](./KSFinalAnySourceCheck.lean)、[证明项路径](./PATHS.txt)和[回放记录](./verified.txt)。

这里的群论、阿贝尔簇实现和几何对应仍为手证。发生定理未把任意 Hodge 态射提升为代数对应，没有解决一般霍奇猜想。与 [Deligne 的辛嵌入](https://www.jmilne.org/math/Documents/DeligneSV.pdf#page=15)、[Noot 的提升](https://irma.math.unistra.fr/~noot/publications/pp-jrms.pdf#page=10)、[Abdulali 的有效扭转](https://arxiv.org/abs/math/0410024)及 [Pineda Montoya 的几何有限检验](https://hexagonmath.org/pdf/2612.03733v1)相关，不主张已排查全部优先权。
