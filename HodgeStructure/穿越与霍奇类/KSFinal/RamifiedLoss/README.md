# 一份共同的根与逐格精确的整数费用

[几何手证](../PolarBridge/MATRIX.md)从中央曲线类和任意完美复形出发。这里形式化其中完整的方程、删去若干条件后的共同解、最低费用与专著的两种最小值。几何模型和方程模型之间的两向证明仍在手证中。[多个曲线类先相加](../PolarBridge/JOINT.md)也是几何手证。

## 主要定理

固定行数 $n>0$、列数 $m$、每格上界 $W$、初始相同阶数 $r$ 和基本费用 $B$。给定 $M$ 的每一格 $0\le M_{ij}\le W$，在第 $i$ 行设置编号 $0,\dots,W$ 的方程。编号零的方程必须通过，其余每个条件可花二单位删掉。要通过剩余条件必须给**同一个**根。每列的分歧次数固定为 $m+j$，此处 $1\le j\le m$。

[all_tables](KSFinalRlUniversal.lean) 在一个固定的二参数多项式系统里实现所有这样的矩阵。不同输入只改变第二个底变量在 $r+1$ 次的系数。全部低阶截断相同。允许删去任意条件后，每格最低费用恰为 $B+2M_{ij}$。窗口内不属这些列的分歧，要么无解，要么费用超过 $B+2W$。因此在阈值 $B+2s$ 下，要选至多 $k$ 个分歧覆盖全部标签，恰好等价于在 $M$ 中选至多 $k$ 列，使每行至少有一格不超过 $s$。

把通过阈值的正方向作复线性展开，测试坐标单位向量。原行可选取 $k$ 份时的最小误差以及所有连续满射表示下的稳健分支和稳定核两种最小误差，均由该覆盖准则给出零或一。新表示要求对应策略非空。证明项经 [TurnBook](../../Turn/TurnBook.lean) 与 [SupportMenu](../../Support/SupportMenu.lean) 进入专著 `StructureCompetition.theorem1_simultaneous_minimum`。

## 证明分层

* [encode、count、encode_injective](KSFinalRlEncode.lean) 将每格写成同组可选中心的测量要求，编号零始终可用。
* [take_row、take_shared](KSFinalRlShared.lean) 直接取 $\beta_j+t^N$，使所需的一批不同方程同时消失。没有把逐项可解当作共同可解。
* [recover、recover_at](KSFinalRlRecover.lean) 由截断上的真实方程恢复必删集合。[exact_price](KSFinalRlCharge.lean) 证明精确最小值。
* [exact_cut](KSFinalRlCut.lean) 与 [exact_score](KSFinalRlScores.lean) 把阈值测试转换为原整数矩阵的覆盖问题及两种内在最小值。
* [all_tables](KSFinalRlUniversal.lean) 同时给出方程模型和任何满足两向比较的实现模型的结论。

## 与真实几何之间还有哪一步

[Comparison](KSFinalRlCharge.lean) 的输入中没有要求矩阵里的任何一个最优值。它仅要求给定任意不太贵的实际候选后，可以删去相应预算内的若干项并取到一个共同根。反向则要把任意这样的共同根实现为对应费用的实际候选。对明确给出的方程费用 `Charge`，两条条件由 `paid` 证明。对三维簇上允许任意完美复形的费用，下降取决于按实际负项选择部分吹下和[支撑的交错迹](../PolarBridge/PERFECT.md)，上升取决于严格变换与全变换的比较。两步都没有直接用 Lean 形式化。本包也不预设有理霍奇猜想。

## 回放

在本目录运行 `python -B verify.py`，可指定 `--packages`、`--repo` 和 `--sources`。读取专著仓库 `fe18309ba63388af480aa1ebd3190139ce9bdd05` 的九个模块，Support 三个、Turn 一个、RamifiedJet 两个、QuarticJet 四个、RamifiedPattern 十二个以及本层七个证明模块和一个审计模块，共 39 个模块。Lean 4.37.1，`--trust=0`，单线程，警告视为错误。检查本层 34 个声明，只允许 `propext`、`Classical.choice`、`Quot.sound`。[观察器](PATHS.txt) 检查 92 条证明项路径，再用 `leanchecker --fresh KSFinalRamifiedLossCheck` 回放。见[核验记录](verified.txt)。
