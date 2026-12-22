# P3 增补核对 · §5 临界容差

**有限候选集合已穷尽球、球面及全空间的有限误差值。** 原文的候选是一个上界集合，未要求每个候选都导致跳变。单独导入 `StructureCompetition.MatrixPolynomial.CriticalErrors` 可用有界测试、分块和通用的全线标量结论。`StructureCompetition.MatrixPolynomial.CriticalGlobal` 再导入 `GlobalLine`，给出全空间实际扩展实值误差的实例。

## 结论与推理

* `CriticalSets.lean` 从多项式本身取得有序极值和临界值。`finiteRangeEndpoints_eq` 证明原始分支的有限闭值域端点集合正是临界值集合。无需另给极值枚举或排序假设。由 `mem_criticalHalfGaps_iff` 和 `mem_criticalTolerances_iff`，全线集合是零和任意两个不同有限端点正间距的一半，球上再加入每个有限端点到 \(-R\)、\(R\) 的距离。两个集合都有限，值域端点重复或没有有限端点时仍含零。
* `CriticalTransfer.lean` 将 \(t\le\delta\) 中未跨越任何候选的条件转成实数不等式。给定较小容差下的一个待测点，所有严格在其左边的上端点和严格在其右边的下端点给出新点必须满足的界。若界相遇，必已跨过某个端点半隙或到测试端点的距离。故能选出新点，较大容差下覆盖新点的任何分支在较小容差下都覆盖先前选定的待测点，允许它在测试区间端部。
* `CriticalCover.lean` 的 `critical_reduction_ball`、`critical_reduction_univ` 将任意非负容差向下取到不超过它的最大候选，保持每个标量子族的覆盖判定和最小覆盖数。距离恰好等于容差的接触仍算覆盖。
* `CriticalEndpoint.lean` 的 `intervalCover_iff_endpointCover` 将实区间覆盖化为有限端点比较。先检查左端有向右延伸的所选区间，再检查每个落在测试左闭右开区间内的所选右端点能否继续向右。使用扩展端点，故同一证明涵盖全线。若覆盖失败，取从待测点左侧开始的最远右端就会违背这一检查。`tauBall_endpointCoverCount`、`univ_endpointCoverCount` 使标量计数无需枚举矩阵逆像词。这是有限数学判据，未主张任意实系数可作数值精确比较或给出运行时间界。
* `CriticalErrors.lean` 的 `critical_endpoint_formulas` 给出球及球面实际稳健误差作为最小成功候选。由 `critical_native_errors`，两种分量规则均成立。球面含单字母情形。对非空有限个正阶块，`critical_reduction_blocks` 同时保持各块的覆盖数，`critical_block_errors` 表明四种实际误差都属于各块候选的并集。
* `CriticalGlobal.lean` 中 `critical_global_error`、`critical_global_least` 和 `critical_global_formula` 对全空间真实分量误差给出有限候选计算。若成功半隙集合为空则误差为 \(+\infty\)，否则最小成功候选恰为误差。沿用 `GlobalLine` 的正预算公式和 `GlobalMenu` 的扩展非负实数上确界。

## 输入与复核

使用 WSL Ubuntu 空目录 `/home/nuodeng/mf25-4371/criticalverify.YqpaLhcP`，解包盲审输入 `p3coeff-lean.tar`，SHA-256 为 `8c88e3408884ac7485d597bbfcb95e32d302aa86643cf7393a8011e0e5442384`。只链接依赖包，Lean 4.37.1，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。先复制前五个模块，后加入 `CriticalGlobal.lean` 和 `GLOBAL.zh.md` 所列的 `GlobalMenu.lean`、`GlobalLine.lean`。

| 源文件 | SHA-256 |
|---|---|
| CriticalSets.lean | `56f62d9e7727395f6d8bf83e37e66b68c9ec21d17ef45d0d02494584617cf430` |
| CriticalTransfer.lean | `81979016c9ebfc34932ae6ca08132bb12ca26923614af36646325982e3c7c7be` |
| CriticalCover.lean | `01ddef96cf0936145e858557f952bbe41d9206df5e5ad2bfa72e1c829bcbce9f` |
| CriticalEndpoint.lean | `b22a0d3df8a06f529514b6de095093b1a174102d9b2be9a220ba053ed6530447` |
| CriticalErrors.lean | `a88a43c59a99b7943bd4b72c5ea146cfa99b7a588a1266ba3db6bc72c0f9f94a` |
| CriticalGlobal.lean | `74389114d8ab30aa98da04ba49a0979003d093fd3f193c6b8d604690764cd77d` |

```bash
export LEAN_NUM_THREADS=2
lake build StructureCompetition.MatrixPolynomial.CriticalErrors
lake build StructureCompetition.MatrixPolynomial.CriticalGlobal
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
for f in StructureCompetition/MatrixPolynomial/Critical*.lean; do
  lean --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true "$f"
done
```

两次重建成功，六个新增源码分别通过 `--trust=0`。35 个本地依赖闭包源码与专用树逐字节一致，对 36 条公开定理及引理逐名运行 `#print axioms`，另用 `Lean.collectAxioms` 核查本地 35 个模块的 1421 条声明。新增六个模块共 65 条声明，含生成项。两种检查均只见 `propext`、`Classical.choice`、`Quot.sound`。

对首批 32 个本地模块执行 `leanchecker --verbose StructureCompetition`。补入全线实例后，对另三个模块执行下列命令。两次退出码均为 0，合并后的 35 个重放模块名与本地构建清单逐项相同。重放范围是各模块在各自导入环境中的新常量。

```bash
leanchecker --verbose StructureCompetition.MatrixPolynomial.CriticalGlobal \
  StructureCompetition.MatrixPolynomial.GlobalMenu StructureCompetition.MatrixPolynomial.GlobalLine
```
