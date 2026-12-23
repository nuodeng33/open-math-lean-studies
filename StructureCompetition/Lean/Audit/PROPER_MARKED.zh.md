# 第七章　有界化、兼容坐标与三种同伦

作者自检。对照研究树 `9cb4492429ef0e7cd4545874d4c7b2ac36c991f2` 的 `StructureCompetition/PROPER-CORE.md` §§2、4。入口 `StructureCompetition.Intrinsic.BoundedProvider`。

## 图的归约与高度规则

`Reduction.balanced_of_bounded` 对任意原始线性空间先取有限个线性坐标，接着调用开单位球同胚。其图可用
\[
 t=\operatorname{dist}(x,0),\qquad s>0,\qquad s^2=1+t^2,\qquad sy=x
\]
表示。辅助坐标空间取最大值范数，距离球已由有限个多项式不等式给出。原参数像与两个标记一起送入球内，利用同胚的单射性把输出坐标的半代数图传回。故有界图输入已经足够。

`BalancedChart` 输入有限偏序的坐标，底集的坐标像、两个标记的像都由闭半代数复形中支撑的最大顶点归属决定。每个点坐标非负且和为一，支撑为链，归一化后任意缩小的支撑仍合法。每个坏顶点 \(i\) 取 \(h_i=x_i\)，\(r_i=\sum_{j>i}x_j\)。在该顶点正的链上，严格在它上面的顶点正是原文求和所需的顶点。顶点不正时对应约束自动成立。坐标在环境空间截到 \([0,1]\)，并增加 \(r=0\)、\(h\) 为复形截断距离的约束，排除复形外的伪点。空复形用常数一作距离守卫。`rule_domain` 从这些约束严格推出所需底集，足以应用通用的幂次与局部提升结论。

## 同伦的原坐标公式

把坏顶点乘 \(1-t\) 并保留好顶点，再除以总和 \(D\)。最大正顶点为好顶点，故总和始终为正，最大顶点及其余标记保持。由 \(D\ge1-t\) 得 \(\gamma=(1-t)/D\in[0,1]\)。对坏顶点有 \(h`_i=\gamma h_i\) 且 \(r`_i\ge\gamma r_i\)，因而旧高度对新点仍然可用。终点全部坏坐标为零，可以升至一。

逆映射把底层点送到归一化终点的高度一。下层用归一化轨迹，上层先保持原高度完成相同运动，再竖直插值到一。零层允许集分别为空、原稳健点、整个稳定核，三种取法都保持。分母由正性与多项式图关系处理。`OriginalCoordinates` 把两边映射和两条同伦的精确半代数图一起传回最初的参数嵌入。`OriginalPresentation` 同时把适当表示传回。

`proper_of_bounded` 给一般开放限制的正层同伦。`full_of_bounded` 给最大开放限制的同一适当表示、两种全局菜单最小值及三种半代数同伦等价。此入口仍以一般有界族的兼容坐标存在性 `BoundedProvider` 为输入。作者在这里没有把有界化当作一般剖分证明。此前 `proper_simultaneous_minimum`、`stable_equivalence` 的结论不依赖这项输入。

## 核验

Windows 原生 Lean 4.37.1 按 `--trust=0`、`-DwarningAsError=true`、`-DautoImplicit=false`、`-DrelaxedAutoImplicit=false` 核对，逐个名称经官方 `LeanChecker.replayFromImports`，公理仅三个标准公理的子集。按文件名序写小写 SHA-256、两个空格、文件名和 LF。

|累计源数|本批源数|依赖闭包|具名证明|清单 SHA-256|
|---:|---:|---:|---:|---|
|87|9|154|49|`0cff9b751dde178a47e76478ea4cee20a229511c50d4e5825e6aa9efded02486`|
|93|6|158|20|`605e5ded271b358c4f17fe64e5958a84728001fc394b7ff2345b7cf03fde6a5c`|
|99|6|166|17|`7a4d461f7d9d2fea32fc84c776ab35115f15f78396ceed8a6f3edde34fa9d566`|
