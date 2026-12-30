# 等长等费用的 Fermat 目标能实现哪些共同下界

答案是任意有限选择表。给定 $k$ 个选项及有限多个请求，每个请求可以接受任意非空子集。取 $k\ge2$ 和 $M=2^{k+2}$，按[二幂 Fermat 角色的生成规则](../Surface/GEOMETRY.md)，可以在同一张超曲面上取每行恰含 $8k$ 个坐标、最低费用相同且都为 $2k-1$ 的目标。任意一批目标能共用一份精确实可加下界，当且仅当对应的选项集合有公共元素。即使允许所有连续满射重表示，专著的相应表示最小值仍由这个覆盖问题决定。这里使用专著的复振幅关联空间，不能将它换成任意代数实现空间。

[证明](LAW.md)还给出两项加强。

* 每行最小值为零的任意非负整数矩阵，都可以作为标准下界的误差表。而且任意其他实可加下界在全部这些目标上，都被标准下界的同一份凸组合支配。允许任意实误差与多份下界时仍有精确公式。
* 当 $k\ge3$，这个统一次数在二幂次数里已经最小。下界允许每行有不同长度与费用。对一份实下界，保持上述 $k$、次数、长度和最低费用不变，只改变请求族，就能使统一容差临界值从 $0$ 到 $(k-1)/k$ 每隔 $1/k$ 取一档。另见[七条线的例子](EXAMPLES.md)。

## Lean 入口

均在 `KSFinal.UniversalCost`。目标是多重集，每个槽上的共轭读数由该槽的字决定。轨道计数针对有序坐标，未将坐标置换再商掉。

| 结论 | 文件 |
|---|---|
| 全部价格的共同支配及真实四字取等 | [dominates](KSFinalUcEnvelope.lean)、[attain](KSFinalUcRead.lean) |
| 任意非负整数误差表与多份下界的表示最小值 | [cover_game](KSFinalUcGame.lean)、[integer_games](KSFinalUcIntrinsic.lean) |
| 以所有可生成目标为下界范围的最小统一次数 | [least_degree](KSFinalUcOptimal.lean) |
| 最高阶字、单位下读数的单射及完整选择表 | [injective](KSFinalUcOrbit.lean)、[realize](KSFinalUcComplete.lean) |
| 固定同一次数下全部 $u/k$ 临界值 | [whole_grid](KSFinalUcRational.lean) |

`realize`、`integer_games` 和 `whole_grid` 均经 `SpectralMenu.intrinsic_of_iff`、`SupportChoice.minimum` 调用 `StructureCompetition.theorem1_simultaneous_minimum`。形式化结论使用每个请求已指定的代表。各行允许[独立选择最有利的共轭](GALOIS.md)时，另有一组较长的显式目标，论证目前为手证，未主张在这个口径下仍有同一个次数下界。角色与几何比较也是手证。

## 回放

在本目录运行 `python -B verify.py --repo <包含固定专著提交的本地仓库>`。依赖 [Rounding](../Rounding) 及上游目录，[专著固定提交](https://github.com/nuodeng33/open-math-lean-studies/tree/fe18309ba63388af480aa1ebd3190139ce9bdd05/StructureCompetition/Lean)取九个模块。`--sources` 指定含 Chord、Support、Turn 的目录，`--packages` 指定数学库依赖。Lean 4.37.1 单线程 `--trust=0`，警告视为错误。共 130 个本地模块，含本层十三个证明模块及一个公理审计模块。核验 83 个声明，允许公理仅 `propext`、`Classical.choice`、`Quot.sound`。[只读观察器](PATHS.txt)核对 107 条证明路径，再由 `leanchecker --fresh KSFinalUniversalCostCheck` 回放。见[核验记录](verified.txt)。独立整数核对可运行 `python -B check_universal.py`。
