# 第七章　任意固定闭目标上的最大开放限制

作者自检。对照 `9cb4492429ef0e7cd4545874d4c7b2ac36c991f2` 的 `StructureCompetition/PROPER-CORE.md` 主定理与 §§3–4。入口 `StructureCompetition.Intrinsic.RelativeMinimum`。

## 固定目标和不依赖剖分的结论

`RelativeTarget` 的 `OpenRestriction f L M` 在 \(M\) 的每个点测试所有邻域与 \(M\) 的交，要求其像包含 \(L\) 中的相对邻域。`OpenAt` 在原参数空间中作同一测试，`Robust` 取其内部。`Largest` 同时要求限制开放及包含所有开放限制。\(L\) 在所有定义中保持固定，允许严格大于原像闭包。

`Relative.fixed_target` 的输入为原参数嵌入、连续半代数输出图、闭半代数目标 \(L\)、输出落入 \(L\)、半代数 \(M\) 和 `Largest f L M`。无需 \(M\) 局部闭，允许空参数空间。输出为同一高度规则和阈值，对所有充分大整数 \(k\) 有完整的 `FixedModel`。该结论不要求兼容剖分，也不要求预先给出稳健点集的半代数性。

上层任一相对开放限制的投影在下层仍是相对开放限制。反向在正层使用局部提升，在零高度用连续零截面，于是 \(q^{-1}M\) 是上层最大开放限制。零截面点开放当且仅当相应下层点开放，取内部并结合正层开性得到
\[
 R_{fq,L}=Q^+\cup(R_{f,L}\times\{0\}),\qquad q(R_{fq,L})=M.
\]
正层、稳健层和最大开放限制三者各自的连通分量都与 \(M\) 的分量双射。`ExactOutputs` 给出配对分量的投影像和复合函数的实际输出集等式。

## 同伦结论

`Relative.homotopy_of_chart` 从同时标记 \(M,R_{f,L}\) 的兼容坐标给出三个投影的半代数同伦等价。`Relative.homotopy_of_bounded` 将坐标存在性压缩到有界输入，并要求 \(R_{f,L}\) 的半代数性。`FixedHomotopy` 的这些同伦、组件和适当表示均使用同一 \(k\)。此处的 \(M\) 和两个半代数性见证及有界标记输入仍由外层定理供给。菜单最小值的 `IsLeast` 只在原闭像目标的应用版 `proper_simultaneous_minimum` 中给出。

## 核验

Windows 原生 Lean 4.37.1 严编依赖闭包 173 个模块，参数 `--trust=0`、`-DwarningAsError=true`、`-DautoImplicit=false`、`-DrelaxedAutoImplicit=false`。新增六个证明模块用官方 `LeanChecker.replayFromImports` 按完整模块名逐一核验，检查 15 个具名证明的公理。按文件名序写小写 SHA-256、两个空格、文件名和 LF，125 源清单摘要为 `f0d84fa7d2e6316c0c28b5337b9b2428db43cbcc4dd5e56a091fe3ec5a984846`。

截至该清单，作者逐批记录覆盖 125 个源及 398 个具名证明，17 批全部逐模块重放，公理只含三个标准公理的子集。已核对 199 个本地缓存条目的源哈希与工程对应源一致。这是作者自检范围，未计入独立审查或工程根的干净重建。
