# 第七章　同一适当表示达到两种菜单最小值

作者自检。原稿取自 `9cb4492429ef0e7cd4545874d4c7b2ac36c991f2` 的 `StructureCompetition/PROPER-CORE.md`、`StructureCompetition/STABLE-CORE.md` §1。主定理 `StructureCompetition.Intrinsic.proper_simultaneous_minimum` 位于 `ProperMinimum.lean`。导入 `AllNorms` 也能得到两个补充结论。

## 量词与表示

`proper_realization` 从原始嵌入 \(e:P\to E\)、半代数输出图、半代数 \(e(M)\)、闭半代数目标 \(L\) 及 \(f\) 限制在 \(M\) 的连续性、值域和相对开性出发。输出一个高度规则及阈值 \(N>0\)，对所有整数 \(k\ge N\) 给出 `Realizes`。这同时包含相对闭性、半代数表示、适当投影、连续零截面、紧区间纤维、纤维保持的强形变收缩、正高度像精确等于 \(M\)、正高度上的相对开性，以及每个中间集到 \(M\) 的逐分量双射。`Realizes.positive_open_map` 给出子类型之间的 `IsOpenMap`。输入无局部闭性要求。

取 \(M=\mathrm{stableCore}(f)\)，\(L=\overline{\mathrm{range}(f)}\)。主定理只假设 \(e\) 是嵌入、\(f\) 连续、`Diagram e f` 半代数。稳定核的半代数性和相对开性分别来自稳定化及最大不动点。`AttainsProper` 给出上层稳健点等于正层并上原稳健点的零截面，上层稳定核等于稳定核的全原像。两种分量各自与下层稳定分量一一对应，输出集逐一相等。空参数空间允许，空指标菜单的值按现有实数 `sInf` 定义处理，未给它额外的优化意义。

## 最小值与范数

`Minimizes` 对任意非空紧测试集和任意正菜单数给出两个 `IsLeast`，比较类是原 `robustCosts` 与 `stableCosts` 的所有连续半代数满射。所选表示本身适当、有连续截面及连通纤维。原下界用 `presentation_lower`，空源另按满射的定义域必空处理。严格优势对所有表示成立的充要条件也随之得到。

由分量双射重编号有限菜单，`move_menu` 保持菜单大小及每个菜单的误差。`Contact.Simultaneous` 的值相等对任意测试集和任意自然数菜单大小都成立，包含自适应误差。`Contact.all_norms` 对每个 `RealNorm` 在其 `WithNorm` 中计算原分量输出集的误差，并保留同一个表示和同一分量配对。

这些结论不需要一般兼容三角剖分。`BalancedChart` 单独定义 §4 所用的有限偏序坐标资料，尚未由该定义推出资料对任意输入均存在。本批不把分量结论等同于三种半代数同伦等价。

## 核验

新增九个证明模块及 `BalancedChart` 定义模块。Windows 原生 Lean 4.37.1 以 `--trust=0`、`-DwarningAsError=true`、`-DautoImplicit=false`、`-DrelaxedAutoImplicit=false` 分别核对 134 与 47 模块的依赖闭包。九模块按精确名调用官方 `LeanChecker.replayFromImports`，定义模块另以 `leanchecker -v` 重放。18 个具名证明仅用三个标准公理的子集。按文件名序写小写 SHA-256、两个空格、文件名和 LF，67 源清单摘要为 `19510aff48df70c52a1b2f2f704f7339d368c7370558d62dc8bac51d596e3a0d`，含定义的 68 源清单摘要为 `522a54a72497822e4d7d619f1d259b5b4a8931fb6995a5cf05ac8a296e3a6293`。
