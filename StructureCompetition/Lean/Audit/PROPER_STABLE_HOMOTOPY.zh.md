# 第七章　全原像与稳定核的半代数同伦等价

作者自检。对照 `9cb4492429ef0e7cd4545874d4c7b2ac36c991f2` 的 `StructureCompetition/PROPER-CORE.md` §4。入口 `StructureCompetition.Intrinsic.StableEquivalence`。

`Geometric.Trace` 同时要求连续和嵌入实坐标中的精确半代数图。`Motion` 要求在闭单位时间区间上的联合映射具有这种图，并核对两端的函数相等。`Geometric.Equivalence` 要求正反两映射和两边的复合到恒等的同伦均满足上述条件。`Motion.join` 在两个半区间重参数化，连接点处使用相同的中间映射。

`Region` 在坐标 \((e(x),s)\) 中统一处理正高度点和任选的零层。若两个映射有相同底点，`slide_motion` 用竖直线性插值连接它们。每个竖直纤维是闭区间或去掉零的区间，故插值留在区域内。

`stable_equivalence` 只要求原始参数嵌入、连续输出和半代数图。选择能同时实现全部菜单最小值的同一适当表示。上层稳定核是下层稳定核的全原像，因此零截面在该区域内并给出投影的半代数同伦逆。空集与非局部闭情形同样适用。正高度部分不含零截面，本批不由此推出另外两种同伦。

Windows 原生 Lean 4.37.1 严格构建依赖闭包 145 模块，选项 `--trust=0`、`-DwarningAsError=true`、`-DautoImplicit=false`、`-DrelaxedAutoImplicit=false`。十个新增模块用官方 `LeanChecker.replayFromImports` 逐项重放，核对 30 个具名证明的公理仅含三个标准公理的子集。按文件名序写小写 SHA-256、两个空格、文件名和 LF，78 源清单摘要为 `329d6849b46ea0595293216487c95dba777f691084331d32eb31a87041257e62`。
