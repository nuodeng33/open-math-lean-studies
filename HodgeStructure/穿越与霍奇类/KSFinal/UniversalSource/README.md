# 一个辅助阿贝尔簇同时实现所有最低发生次数

**结论。** 固定一件复阿贝尔簇 $A$。对其所有幂、所有有理不可约 Hodge 成分、所有有效 Tate 扭转，逐个允许临时选择任意阿贝尔簇作为上同调来源。可以预先固定一件有限维阿贝尔簇 $A^\sharp$，使其幂在每个次数上都能同时给出同样的答案。这个性质对 $A^\sharp$ 自身的全部幂也保持。

具体做法只需一次有限扩充。将一次权在各共轭 Hodge 圆上读成正负号。保留同一共轭下的全部 Weyl 位置为一块，在原表的有理张成空间中加入各块独立常数，再取落在其中的全部符号向量。关键是证明这些新符号可以同时由一个有理极化对象实现，而且任意外来簇的字母都能在同一批位置上读入该表。

1. [定理、有限扩充与最少次数](./01-common-source.md)
2. [单连通导群、共同中心环面与权一极化](./02-realization.md)
3. [对任意外来阿贝尔簇的最优性](./03-optimal.md)
4. [只保留原簇目标时的有限检验](./04-finite.md)
5. [一般光滑射影来源的有限检验](./05-geometric-tests.md)

## 数学状态

这里给出真实阿贝尔簇与有理 Hodge 结构的存在论证。转移态射的代数性是另一项数学要求，不能据此直接宣布一般霍奇猜想成立。最后一份说明如何把需要检查的几何转移降到一张有限清单，前提是固定原簇的全部幂已经满足普通有理霍奇猜想。

先行工具包括 [Deligne 的辛嵌入](https://www.jmilne.org/math/Documents/DeligneSV.pdf#page=15)、[Milne 的极化判据定理 2.1](https://www.jmilne.org/math/articles/CMT.pdf#page=3)、[Noot 的 Mumford–Tate 提升](https://irma.math.unistra.fr/~noot/publications/pp-jrms.pdf#page=10)、[Abdulali 的幂与有效扭转](https://myweb.ecu.edu/abdulalis/Vancouver.pdf)以及 [Pineda Montoya 的有限检验](https://hexagonmath.org/pdf/2612.03733v1)。本组未作完整的文献优先权判定。特别需要独立复核共同提升后的 Hodge 群和带中心的所有新符号的有理实现。

## Lean 边界

* [符号与幂等](./KSFinalUsLetters.lean)验证分块常数扩充及测试限制。[整数读数](./KSFinalUsBands.lean)从同一块上的二元差得到整余根约束。
* [极小余量](./KSFinalUsDemands.lean)与[有限检验](./KSFinalUsFinite.lean)证明正负余量偏序的有限性及任意可加实现判据向全体目标的传递。
* [最优性](./KSFinalUsOptimal.lean)在给定符号读取条件下，对接[主导路径与线性损失](../HodgeWidth/README.md)，给出一个最短路径同时比较所有读取系统。

构造实际 Hodge 群和阿贝尔簇、识别联合余特征、各代数几何对应仍为手证。Lean 检验的外来系统输入是可核对的分块读数条件；从几何系统推出该条件见第三份。

保留相邻的 HodgeWidth 目录，执行 `python verify.py --packages /path/to/.lake/packages`。使用 Lean 4.37.1、`--trust=0 -j1 -DwarningAsError=true` 与 `leanchecker --fresh`。参看[公理清单](./KSFinalUniversalSourceCheck.lean)、[证明依赖](./PATHS.txt)和[回放记录](./verified.txt)。
