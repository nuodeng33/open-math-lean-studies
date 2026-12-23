# 第七章　两个统一幂估计

作者自检，依据 `9cb4492429ef0e7cd4545874d4c7b2ac36c991f2` 的 `StructureCompetition/PROPER-CORE.md` §1。入口 `StructureCompetition.Intrinsic.PowerBounds`。保留前二十二个文件，新增十个，文件名序小写 SHA-256、两个空格、文件名、LF 的三十二源清单摘要为 `ede1cf8c104be73fe6ff85418cae6fcd90ea9ebdf0d51ccee0a29488c93ab377`。

## 指数与阈值

`PowerEstimate.gap` 给定共同的半代数谓词，先选正整数 \(B\)，再对每个空内部纤维选阈值。所有正向量只需首坐标小于该阈值，即有相邻两项满足 \(d_i^B<d_{i+1}\)。`distance_gap` 对距离向量用每个分量的 1-Lipschitz 性和 Hausdorff 维数验证空内部。所用维数上界是目标环境空间的实维数，可以大于原稿中目标子集的维数。此处距离像族的半代数性仍是输入。

`graph_estimates` 在 \((0,1)\) 上使用图的半代数性。一对估计共用正整数 \(N\)，最终正的函数最终满足 \(s^N<f(s)\)，趋零的函数在值属于 \([0,1]\) 时最终满足 \(f(s)^N<s\)。阈值可以随参数而变。`uniform_choice` 将二重最终成立的半代数条件 \(P(p,s,t)\) 推进到整个 \(0<t\le s^N\)，`horizontal` 对小 \(t>0\) 给出满足 \(s^N=t\) 的正见证。后两式便于对开集像直接取幂估计。

## 证明路线

对决定谓词的有限多项式逐个证明，专化后若非恒零，在充分小的正快速递减向量处，绝对值有最后坐标的统一幂下界。临时增加首坐标以处理常数项的非统一大小。拆出末变量后，按多项式次数递归。若常数项恒零，可抽出末变量；否则用前一坐标的下界压过末变量项。有限取大后，所有符号在这些点附近局部不变。空内部纤维不能含这种点。固定首坐标时，末变量正区间连通，局部不变即给出整段一致性。上述论证直接导出两个估计，未另证具有显式次数和的零化多项式版本。

Windows 原生 Lean 4.37.1 隔离构建，共 92 个依赖及目标模块。使用 `--trust=0`、`-DwarningAsError=true`、`-DautoImplicit=false`、`-DrelaxedAutoImplicit=false`。十个新源逐项 `leanchecker -v` 通过，37 个具名证明的 `#print axioms` 仅用三个标准公理的子集。
