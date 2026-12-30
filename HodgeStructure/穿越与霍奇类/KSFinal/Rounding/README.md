# 全部请求的舍入阈值和专著中的表示最小值

见[定理和证明](LAW.md)。二幂次数 $M=2^{a+2}$，$a\ge2$。允许任意数量、任意长度的可生成目标，每个预算按该目标真正的最低曲面输入次数计算。

* 容差 $0\le\varepsilon<1/a$ 时，对任意有限族，任意份数的全局有效实可加下界能否覆盖该族，与容差为零时完全相同。每份近似证书都可在它已覆盖的那批目标上换成一份整数证书。
* 容差为 $1/a$ 时，有一批 $a$ 个四字目标，一份近似证书可行，一份精确证书不行。两份精确证书已够。
* 在同一批输入上，把请求改为各缺一个位置的总和。任两项共用一份证书的最小容差恰为 $1/2$。全部菜单的精确公式见[共同下界](../SurfaceBridge/README.md)。

这里比较的是同时给出最低价证据的能力。它不同于对固定容差后复振幅响应所测量的表示误差。在响应模型中，低于阈值时 $W,W_R,W_M$ 和相应的连续满射重表示下界仍由零容差的覆盖状况给出。

## Lean 入口

均在 `KSFinal.Rounding` 内。

| 结论 | 文件 |
|---|---|
| 从任一全局近似价格换到一张精确整数表 | [threshold_bound、precise](KSFinalRnBatch.lean) |
| 任意有限批次可共用精确价格的充要条件 | [all_prices、approx_iff](KSFinalRnExact.lean) |
| 实际四字族上的下界与等权平均 | [threshold_single](KSFinalRnSharp.lean) |
| 逐份替换及专著表示下界 | [substitute、covers_same、stable](KSFinalRnMenu.lean) |
| 统一阈值的充要条件及两种临界值同时实现 | [critical、coexist](KSFinalRnCritical.lean) |

`stable` 和 `coexist` 经 `SpectralMenu.intrinsic_of_iff`、`SupportChoice.minimum` 调用 `StructureCompetition.theorem1_simultaneous_minimum`。角色与代数类之间的比较见[范围说明](../Surface/GEOMETRY.md)，仍是手证。

## 回放

在本目录运行 `python -B verify.py --repo <包含固定专著提交的本地仓库>`。依赖 [Helly](../Helly)、[SurfaceBridge](../SurfaceBridge) 及上游模块。[专著固定提交](https://github.com/nuodeng33/open-math-lean-studies/tree/fe18309ba63388af480aa1ebd3190139ce9bdd05/StructureCompetition/Lean)取九个模块。`--sources` 指定包含 Chord、Support、Turn 的目录，`--packages` 指定固定数学库依赖。Lean 4.37.1，单线程，`--trust=0`，警告视为错误。共 117 个本地模块，含本层五个证明模块及一个审计模块。核验 24 个声明，允许公理仅 `propext`、`Classical.choice`、`Quot.sound`。[只读观察器](PATHS.txt)核对 78 条证明路径，再以 `leanchecker --fresh KSFinalRoundingCheck` 回放。见[核验记录](verified.txt)。
