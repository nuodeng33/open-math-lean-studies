# 第七章独立盲验

## 范围

先读本地研究提交 `9cb4492429ef0e7cd4545874d4c7b2ac36c991f2` 的三份原稿，记录量词和边界情形，再读 Lean 定义与证明。三份工作区原稿与该提交的字节相同。外部重述复用了被审证明，独立检验其接口和可推出的结论。

## 原稿核对

| 位置 | 关键量词与风险 | 实际依据 |
|---|---|---|
| INTRINSIC §1 | 无限族的下确界未必达到，有限族有最优菜单、覆盖等价与私有点判据 | `tendsto_W_atTop`、`nonattainment_example`、`W_le_iff_closed_nbhd_cover`、`private_target_characterization`、`maximal_choices`。 |
| INTRINSIC 定理 1 | 相对输出闭包定义开性。分量开、道路连通，闭输出覆盖。允许无限细化族，比较优势时才要求稠密 | `attainability`、`maximal_strategies`、`confined`。有限性、局部道路连通性、稠密性均可从半代数图和原有条件推出。 |
| INTRINSIC 定理 2 | 开满射时两个开性集合取原像，有限误差只增，自适应误差守恒。纤维连通、proper、覆盖映射分别充分 | `theorem2_errors` 单列分量满射条件，`open_presentation` 提供三项推论。另有有限对称商、非空被动因子、等距运输。双开半线的真实分量跳变见 `presentation_jump`，极大成员无私有点及恒等映射见 `redundant_maxima`、`coarsened_identity`。 |
| INTRINSIC 定理 3 与 §3–4 | 每个正菜单大小分别量化所有实范数，测试球随范数改变。光滑边界有对称条件，双向扰动容许不同指标集 | `theorem3_norm_robust_strict_advantage`、`boundary_smooth_norm_iff_span`、`two_sided`、`stable_strict`、`hausdorff_perturbation`。两轴换范数见 `two_norms`，三次族的一致有界逆像和实际分量误差见 `uniform_jump`，有限模式见 `hitting`。 |
| STABLE-CORE 定理 1 | 每步固定基底，在输出闭包维数步稳定。所有连续半代数满射参与比较 | `glaeser_distance` 用实际嵌入的扩展距离，空纤维取无穷。`dimension` 取线性投影有非空内点的最大维数。`stabilization`、`least_errors`、`strict_iff`、`presentation_adaptive` 的表示条件不要求开性、proper 或截面。 |
| STABLE-CORE 定理 2 | 包含 (1,2) 及所有 d,r ≥ 2。源闭、连通、半代数，线性投影的限制 proper 且满。每步 j<d 各有一个覆球分量，末步及两种规则都恰需 r 个 | `sharp_projection` 测试欧氏单位球。外部 `CheckSharp` 对三个末端族分别验证有限且非空，把误差等式转换为实际有限覆盖的最小基数，排除了只取下确界的漏洞。另核对 `sharp_count` 对最小菜单内各闭输出给出互异性和相对于该菜单的私有点。 |
| PROPER-CORE 任意开限制 | M 可空，无局部闭前提，L 为任意闭半代数目标。一个阈值适用于全部足够大的指数 | `proper_realization` 返回 `PositiveModel`。外部 `CheckProper` 用正部与零截面恢复 Q 在原坐标的半代数性，检验相对闭性、区间纤维、正部像、相对开性与两组合成同伦。`Realizes.collapse` 固定投影和零截面。 |
| PROPER-CORE 最大开限制 | 任意指定的闭目标与菜单应用中的输出闭包须分别处理 | 初检发现只对输出闭包给出最大限制时描述不全。新补的 `proper_fixed_target` 和 `proper_largest` 处理任意指定的 L，所需半代数性由图推出。外部 `CheckTarget` 直接用 L 的邻域检验稳健域、最大性、原始输出与三组同伦。 |
| PROPER-CORE 同时最优 | 同一 proper 表示实现两类极小值及三组半代数同伦等价 | `proper_minimum_and_homotopies` 先于 K、j 选取投影。外部检验用任意 `RealNorm` 重新测量分量输出。所有范数共用同一表示依据分量对应、原始像相等与有限维范数拓扑一致，未主张换范数后误差数值不变。 |

## 证明路线与边界

- `Semi` 用有限多项式族的符号一致性定义，`Diagram` 为实际嵌入后的图。兼容剖分与有界化经过组合，外部重述没有另加剖分、图册、幂模或分量有限性假设。
- `uniform_vanishing` 给出空内点纤维的统一次数上界。`graph_estimates`、`gap` 通过多项式符号稳定性论证，指数先于参数，阈值可随参数变化。提升时可以目标环境维数选取更多半径，稳定步数定理仍使用内在维数。
- `Trace` 同时要求连续与半代数图，`Motion` 明确两端，`EquivOver` 给出投影与逆映射的双向同伦。三组等价针对空间，不要求同伦保持输出值。
- 目标差异确实影响命题。例如常值映到实线时，对全实线开放的最大限制为空集，改取单点输出闭包后为整个源。对两者的区分已在最终检查中保留。

## 独立复验记录

Windows 原生 Lean 4.37.1，编译器提交 `6be762c4573d467cf3159beda61a8e74cc269a36`。按 `lake-manifest.json` 逐包核对提交及已跟踪文件，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。从空目录 `E:\mf25-w37\blind7R` 起步，仅复制所需 Lean 源文件。搜索路径只含该目录、外部锁定依赖与工具链。没有载入仓库或其他验收轮次的项目编译产物。

复验使用冻结的五组入口与八个公理检查文件。191 个业务模块分属 Intrinsic 125、IntrinsicExamples 6、ProjectionBands 23、ProjectionAxis 13、Triangulation 24。加上五个入口、八份公理文件及其余本地依赖，合计 283 个模块。

| 检查 | 结果 |
|---|---|
| 源码与编译 | 全部通过禁用标记扫描，使用 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 逐模块编译 |
| 内核重放 | `LeanChecker.replayFromImports` 按模块全名分批逐项核对，283/283 通过 |
| 命名引理和定理 | 独立抽取并执行 1162 条 `#print axioms`，包含八个公理检查文件列出的 982 项，其中五组新增 620 项 |
| 环境扫描 | 用 `collectAxioms` 检查 2549 个本地声明，其中 1829 个定理常量。仅见 `propext`、`Classical.choice`、`Quot.sound` 范围内的公理 |
| 外部重述 | 四个独立 Lean 文件均以同一组严格参数通过 |
| 191 个业务源文件指纹 | `04792a2e2ff95af8cfc0246d03f8f391f55cbebfcf7d41c3be185b87c6aacc45` |
| 全部 283 个模块指纹 | `5a3a6f666690c465889a62843ebe25d6c3035fa77e60e6a3aa556076860a9e03` |

源文件总指纹按相对 `Lean/` 的正斜线路径以字典序排列。每行写入原始字节的小写 SHA-256、两个空格、相对路径和 LF，再对整体取 SHA-256。外部重述源码见 [检验附件](CHAPTER7_BLIND_CHECKS.zh.md)。

复验覆盖定理命题和所列辅助结论，不涉及文献归属、复杂度或未主张的选择定理。
