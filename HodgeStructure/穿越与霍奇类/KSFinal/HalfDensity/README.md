# 一般有理霍奇类的半数维数定理

对任一光滑连通复射影簇 $X$，记 $h_n$ 是 $X^n$ 的全体有理 Hodge 类总维数，$a_n$ 是其中代数类总维数。若有任何一幂存在缺失，则 $a_n/h_n\le1/2+O(n^{-1/2})$。因此 $\limsup a_n/h_n>1/2$ 便保证全部幂的普通有理霍奇结论。关键是给定高幂的两份已知代数类子空间，能明确写出恢复低幂的推拉乘积。

1. [有限回取及维数不等式](./01-threshold.md)
2. [平方零算子和、中心二项式及 Catalan 数](./02-kernel.md)
3. [置换图、核占比与临界值](./03-density.md)
4. [非迷向时的指数估计和逆 Lefschetz 算子](./04-semism.md)
5. [全迷向时仅用复合、置换不足以改善平方根量级](./05-sharp.md)
6. [高幂只检验一次、同时估计多份缺失](./06-all.md)
7. [广义霍奇缺失总量的离散极限](./07-coniveau.md)

该定理仍未给出任意 $X$ 的超半份额下界，未解决一般霍奇猜想。阈值反例是已知循环子系统，绝不是反例簇。与[有限生成研究](https://hexagonmath.org/pdf/2612.03733v1#page=6)的关系见第六份，未对所有先行文献作排他性优先权判断。

## Lean 的证明边界

* [维数障碍](./KSFinalHdLinear.lean)在有理线性空间上以对偶湮灭子和秩核公式证明配对回取。
* [加入一份二元块](./KSFinalHdStep.lean)和[核的实际线性同构](./KSFinalHdSplit.lean)直接算出任意幂的核递推。[中心二项式](./KSFinalHdGrowth.lean)、[换基](./KSFinalHdConjugate.lean)、[全部二元坐标](./KSFinalHdCube.lean)及[分块直和](./KSFinalHdTiles.lean)由此算出总核维数。
* [测量坐标](./KSFinalHdRecovery.lean)、[三角反演](./KSFinalHdKnown.lean)及[有限回取端点](./KSFinalHdTest.lean)从分块结构和观测维数表得到第一份的有限检验。Lean 用三角反演计算同一核，手证中的 Catalan 表达给出了闭式。[符号与扩大](./KSFinalHdSign.lean)另核验带权符号不抵消和全迷向下的线性代数。
* 真实上同调、代数对应、分块的几何来源、有限生成、渐近估计及广义情形仍是手证。没有将整个代数几何定理称为 Lean 端到端。

运行 `python verify.py --packages /path/to/.lake/packages`。Lean 4.37.1，`--trust=0 -j1 -DwarningAsError=true`，另作 `leanchecker --fresh`。见[公理清单](./KSFinalHalfDensityCheck.lean)、[证明项路径](./PATHS.txt)和[回放记录](./verified.txt)。
