# 第十章七标记的实际位置上界

对照研究提交 `9cb4492429ef0e7cd4545874d4c7b2ac36c991f2` 的 `MultiplicationBudget/general-degree/SEVEN-MARK-MAX.md` 第一节与 `SEVEN-MARK-BOUND-CHECK.md` 第一、二节。业务入口 `StructureCompetition.SevenMarks.Positions`，沿用 `PencilSelection` 与 `SignedGluing` 的实际多项式、乘积程序和极化坐标。

## 固定的弱点

`Data` 保存八个前缀参数、上因子的 16 项、下因子归一化后的 15 项和末次读出六项，共 45 个实数。`Data.F`、`Data.G` 包含各自的旧读出，`Data.Y` 为二者乘积再加末读出。仅假设前缀的 \(h\ne0\)，不限制 \(u,v\) 及任何判别式。`Data.standard`、`Data.weak` 和 `Data.output_degree` 给出首一的 24、20 次弱因子及首一的 44 次输出。

`Data.actual` 的元素是实射影直线上的位置。有限处要求 \(F+\lambda G\) 可由前缀空间内的任意两元相乘再加旧读出得到，无穷处对 G 作同样要求。`Data.exact` 从次数恢复乘积的首项归一化，包括无穷处的 12 次与 8 次两臂。`Data.position_eq` 双向转到六行方程，有限处取实平方根，无穷处用极化线性方程。`difference`、`halfDifference` 和 `polar_direction` 确认无穷处使用的是实际下因子，不能仅凭首向量的平方恒等式判定。

## 次数与恒等退化

以 \(p,a,b,c,d,e\) 表示六行，并令
\[
D=(ab-2pe)/(2h),\qquad F_0=pc+uD,\qquad G_0=pd+vD .
\]
`square_D`、`square_left`、`square_right` 在任意实平方处给出 \(D=(AB)^2,\ F_0=aAB,\ G_0=bAB\)，没有除以前三行。`Curve.degrees` 把三个测试 \(F_0^2-a^2D,\ G_0^2-b^2D,\ aG_0-bF_0\) 的次数分别压到 7、7、5。若无穷处有实际乘积，`tangent_tests` 使次首项也消失，`Curve.smaller` 得 6、6、4。`Curve.count_test` 因而只把无穷处的真实位置计入一次。

三个测试全恒等时，p 为首一二次式，实数正无穷端有 \(p>0\)。若 a 或 b 有一个非零多项式，`recover_left` 或 `recover_right` 在该端除去有限个根后给出真实解，故位置集无限。有限时 a、b 都是零多项式。在 \(p>0\) 处剩余条件为 \(B^2=-e/h\)。`Curve.axial_interval` 排除严格为正，`Curve.last_nonzero` 排除 e 恒零，`Curve.axial_degree` 利用首项为平方排除 e 的二次项。故有限位置包含在 \(pe=0\) 中，另有至多一个无穷位置，共至多四个。

`seven_bound` 给出固定弱点的全部实际位置若有限则至多七个，且任选两个不同位置均可得到输出 Y 的七乘积程序。`Data.two_marks` 单独覆盖含无穷位置的插值。此批只计不同位置。交换两臂后的标记总数、满秩可用标记、同时达到上界的例子另计。

## 作者核验

复用已核对的上游，在私有新目录清洁编译 16 个本地模块。Lean 4.37.1 单线程，`--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`，逐个加锁 `leanchecker -v` 重放。公开具名证明 76 个，互异常量 266 个，含定理常量 179 个。逐项 `collectAxioms` 与 `#print axioms` 核对，44 条仅用 `propext`，222 条用三项标准公理。

`~/mf25-4371/share.7SuODOTN/session/v716.sha256` 按 `StructureCompetition/SevenMarks/` 起算的完整路径排序，行表 SHA-256 为 `c7b3dc5519f69990d3f4bf544d239ee887db6d90de1d4d6d8cfe9f7b8253d54a`。

```text
Actual Axial AxialBound Curve Data Finite Identity Infinity Leading
PolynomialCount Positions RealSquare SquareTests TestHeads TestVariation Thin
```
