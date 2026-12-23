# 第七章　闭高度表示、紧区间纤维与局部提升条件

本批为作者自检。对照研究树 `9cb4492429ef0e7cd4545874d4c7b2ac36c991f2` 的 `StructureCompetition/PROPER-CORE.md` §§2–3，原文 SHA-256 为 `0ff9dbd1e26299f54df26b74dae06f23ff9b9bf7f988546f874eec54bb645ed3`。`Intrinsic` 前七源保持原样，本批新增十五源，合计二十二源。按文件名序逐行写入小写 SHA-256、两个空格、文件名、LF，清单摘要为 `f1480dab0b3dc2ab81a3ee9959810bca18611f82576e3e83b765e1d77d78f940`。入口为 `StructureCompetition.Intrinsic.ProperModel`。

## 无条件的表示

`proper_model` 对任意嵌入 \(e:P\to E\) 及任意 \(M\subseteq P\)，仅要求 \(e(P)\) 和 \(e(M)\) 半代数。先固定一组决定 \(e(M)\) 的有限多项式符号。对每个坏符号型，用连续半代数非负函数 \(r_i,h_i\) 编码，且 \(h_i\le1\)。其判据为 \(r_i=0<h_i\)。所有坏型合起来覆盖整个环境空间中 \(e(M)\) 的补集，因此 \(r_i=0\Rightarrow h_i=0\) 对每个 \(i\) 成立恰当且仅当该点在 \(e(M)\)。此构造容许空集及非局部闭子集。只有由补集中的点实际实现的坏符号型才作为指标，无须预设三角剖分。

拉回 \(P\) 后同一规则适用于所有正整数 \(k\)。相对闭集 \(Q_k\subseteq P\times[0,1]\) 由 \(s h_i^k\le r_i\) 定义。`Presents` 给出表示本身的半代数性，投影是 `IsProperMap`，零截面连续且为右逆。每条纤维的高度像恰为某个 \([0,a]\)，允许 \(a=0\)。正高度部分相对开且投影恰为 \(M\)。压缩高度到零的同伦逐时保留基点并固定零截面，因而证明整个 \(Q_k\) 到零截面的纤维保持强形变收缩。

## 仍需局部提升的部分

`HeightRule.Lifts` 量化每个 \(x\in M\) 和每个 \(x\) 的邻域，只在 \(r_i(x)=0\) 的指标上约束邻域内的见证 \(v\) 满足 \(h_i(v)^k\le r_i(v)\)，并要求这些见证的像包含 \(f(x)\) 在指定目标内的一个邻域。`positive_push` 将此条件用于正高度点，在缩小高度后另外保留非活动指标的不等式。

`proper_core_model` 取 \(M=\mathrm{stableCore}(f)\) 并将目标固定为 \(\overline{\mathrm{range}(f)}\)。假设局部提升，则上层稳健点恰为正高度部分与下层稳健点零截面的并，稳健像等于 \(M\)，上层稳定核则等于投影对 \(M\) 的原像。此批尚未消去 `Lifts`，也未把整个表示到零截面的收缩用作正高度部分到 \(M\) 的同伦等价。

## 核验范围

Windows 原生 Lean 4.37.1 在隔离构建路径中严格编译，进入本批的依赖闭包 82 个模块。使用 `--trust=0`、`-DwarningAsError=true`、`-DautoImplicit=false` 及 `-DrelaxedAutoImplicit=false`。十五个新增模块逐个 `leanchecker -v`，62 个具名证明逐一 `#print axioms`，公理均为 `propext`、`Classical.choice`、`Quot.sound` 的子集。没有改动已有入口和验收脚本。
