# 若某个正 Cartan 倍数可由阿贝尔簇供给，二倍已经可行

**正倍可发生的次数集合只有三类。** 按最高权乘正整数，在对应有理 Cartan 分量上允许任何 Tate 扭转和任一复阿贝尔簇。可行的正整数只能是全体、恰好全体偶数、空集。

* [整权、根格和活跃因子](./01-twice.md)给出三分定理。
* [剩余群与张量平方](./02-residues.md)把有限群证书接回几何输入。
* [六坐标算例](./03-six.md)使用 [Friedman–Laza 权三有理变分](https://arxiv.org/pdf/1301.2582#page=2)。全实域取有理数时非常一般的 Cartan 分量只在偶倍出现，最低次数为 $3k$。域次数大于一时所有正倍均不能出现。

这些结论依赖[任意纯可极化目标的同时发生定理](../AnySource/README.md)。这里的“发生”是有理 Hodge 结构在上同调中成为直和项。并未断言相关转移全由代数对应实现，也未声称上述权三变分已有真实光滑射影簇来源。

## Lean 范围

* [块常数](./KSFinalDbCenter.lean)与[剩余群](./KSFinalDbQuotient.lean)给出整数中心补齐及有限群像的估计。[三分结论](./KSFinalDbSaturation.lean)的输入是各活跃因子的有限群同态与一份被消去的生成元或非零元素。根系分类和这些输入的几何来源见手证。
* [六轴](./KSFinalDbSix.lean)、[字长结论](./KSFinalDbSixCost.lean)与[有理读数](./KSFinalDbSixRead.lean)核验整权、中心消去、两组相反行检验和最小次数。将这些行识别为实际变分的 Weyl 测试仍为手证。

保留相邻的 HodgeWidth、UniversalSource、AnySource 目录，运行 `python verify.py --packages /path/to/.lake/packages`。Lean 4.37.1，`--trust=0 -j1 -DwarningAsError=true`，另作 `leanchecker --fresh`。见[公理清单](./KSFinalDoubleSourceCheck.lean)、[证明项路径](./PATHS.txt)和[回放记录](./verified.txt)。
