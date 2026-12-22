# P2-S07 无向直线与适当商的源码对照

本记录覆盖七个 `Line*.lean` 模块。以下 Lean 声明均在 `StructureCompetition.RankOneAtom` 中。本轮由同一实现者对照数学语义并在独立输出目录机验。独立数学审查和盲审需另行记录。

## 原稿定位

- 快照为 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。[SYMMETRIC.md 第 132–157 行](../../SYMMETRIC.md#L132-L157) 的 Git blob 为 `2674247e30747a8024a8df0cd427c6ca4731fac2`。第 132–138 行先讨论原始参数直接遗忘方向，第 140–157 行另构造适当商。
- [INTRINSIC.md 第 10–25、44–70、97–120 行](../../INTRINSIC.md#L97-L120) 的 Git blob 为 `57c3bad8c474253b1fd44d203bd9680b10120c75`。采用相对目标邻域、开放点集的内部、实际连通分量和欧氏闭像。误差测试集按 [SYMMETRIC.md 第 193–204 行](../../SYMMETRIC.md#L193-L204) 取输出范数的单位球面。两份原稿在本次专用树核对时的内容与固定快照一致。
- 原稿讨论 $n\ge2$，系数域为实或复。代码使用 `[RCLike 𝕜]` 和实权。适当商反例的入口是 [line_square_counterexample](../StructureCompetition/Symmetric/LineSquare.lean#L166)，严格矩形的入口是 [line_thin_components](../StructureCompetition/Symmetric/LineThin.lean#L46)。

## 模型和映射

| 文件 | 数学对象和机验结论 | 主要声明 |
|---|---|---|
| [LineSpace](../StructureCompetition/Symmetric/LineSpace.lean) | 单位迹、秩至多一的自伴原子都是 $u u^*$，其中 $\sum_i\lvert u_i\rvert^2=1$。矩阵幂等，列空间为该直线。两个非零向量给出同一投影当且仅当相差非零标量。该空间紧，在 $n>0$ 时道路连通。 | `line_unit_representative`、`line_idempotent`、`lineOf_range`、`lineOf_eq_iff`、`line_compact`、`line_pathConnected` |
| [LineQuotient](../StructureCompetition/Symmetric/LineQuotient.lean) | 实迹与直线坐标 $(b,P)$ 和闭关联空间 $(P,A)$ 同胚。关联条件直接用 $\operatorname{range} A\subseteq\operatorname{range} P$。投影 $q_1(b,P)=bP$，$q_m$ 逐槽作用。 | `lineIncidence_iff`、`lineIncidence_closed`、`lineIncidenceHomeomorph`、`lineIncidenceHomeomorph_project`、`lineProject`、`lineCollapse`、`lineMap_range` |
| [LineRaw](../StructureCompetition/Symmetric/LineRaw.lean) | 原始输入各列非零的开子域到直线模型的满射逐槽为 $(a,v)\mapsto(a\sum_i\lvert v_i\rvert^2,P_v)$。局部选 $P'v$ 为代表并用其长度平方调整实权，在零权处仍可用。 | `storeLine_section`、`storeLines_open`、`storeLines_surjective`、`lineOf_quotient`、`storedRaw_range`、`lineMap_storeLines`、`storeLines_openLocus_iff`、`storeLines_robust_iff` |

单槽和有限乘积的连续性、适当性、满射、商映射分别见 `continuous_lineProject`、`lineProject_proper`、`lineProject_surjective`、`lineProject_quotient` 及对应的 `lineCollapse` 声明。连续迹恢复第一坐标，复合后的投影因第二因子紧而适当，目标 Hausdorff 性使适当性可回推。连续闭满射给出商映射。

`lineProject_fiber_zero` 和 `lineProject_fiber_nonzero` 分别给出零纤维和非零纤维的集合等式。由 `lineCollapse_fiber` 和 `lineCollapse_fiber_pathConnected`，任一乘积纤维都是各槽纤维的乘积且道路连通。乘积中每个零槽保留整份射影空间，只有所有槽都非零时才可直接应用 `lineCollapse_fiber_nonzero`。例如 $(A,0)$ 即使 $A\ne0$，第二槽仍可任选直线。

`lineProject_inactive_not_open` 在 $n\ge2$ 时排除了零权纤维上每一点的开放性。取另一条直线 $M$，排除方向 $M$ 的开邻域漏掉所有趋于零的非零 $tM$。`lineCollapse_not_open` 还要求 $m>0$，空乘积没有此反例。原始参数到有效原子的直接反例另见 [inactive_not_open](../StructureCompetition/Symmetric/RawAndQuotient.lean)。从原始参数开子域到直线坐标的 `storeLines` 才是这里应用开放满射不变性时所用的映射。

## 鲁棒分量和误差

| 文件 | 对应结论与依赖 |
|---|---|
| [LineLocus](../StructureCompetition/Symmetric/LineLocus.lean) | `lineIndependent_iff` 把无权投影和满列秩与任意非零代表列的线性无关性等同。由 `raw_thin_robust_iff_full_rank` 和 `raw_square_robust_iff` 得 `line_thin_robust_iff` 与 `line_square_robust_iff`。严格矩形须全部权非零，方阵允许至多一个零权。 |
| [LineThin](../StructureCompetition/Symmetric/LineThin.lean) | $2\le m<n$ 时 `lineThinHomeomorph` 给出鲁棒集同胚。`line_thin_components` 给出分量双射并保留精确像与闭像。`line_thin_component_count` 给出 $2^m$ 个分量，`line_thin_distinct_outputs` 给出 $m+1$ 个不同闭像。`line_thin_outputs_eq_raw`、`line_thin_outputs_eq_signatures`、`line_thin_errors`、`line_thin_schatten_gap` 和 `line_thin_opNorm` 分别与原始模型、签名族、有效模型的菜单结果和两类范数相接。 |
| [LineSquare](../StructureCompetition/Symmetric/LineSquare.lean) | $m=n$ 时 `raw_square_join_or_reverse` 给出终点至多差一列翻转的路径。`robustStoreLines_reverse` 在保留无向直线时消去该差别，得到 `line_square_pathConnected`。`line_square_nonsingular_mem` 是非奇异目标的精确可达性。`line_square_full_output` 是整个自伴空间的闭像。`line_square_strict_robust` 给出 $q^{-1}(R_f)\subsetneq R_{f\circ q}$。`line_square_counterexample` 对每个实范数用 `component_every_norm_gap` 与上层实际分量比较，得两层自适应误差均为零，固定误差上层为零而下层严格正。 |
| [LineSpare](../StructureCompetition/Symmetric/LineSpare.lean) | 原稿第 140–157 行明确比较的是方阵和严格矩形。代码另从方阵的稠密连通性和 `rawPrepend_robust` 推出 $0<n\le m$ 的 `line_connected_dense`、`line_pathConnected_robust`、`line_full_output`、`line_all_menus`。这是同一模型的延伸，未将其归入原稿该段的原陈述。 |

## 核对边界

- 原稿采用局部单位向量、微分满射和权重变号等证明语言。代码以每个指定代表处的局部截面、相对开放性和路径直接证明所需结论。没有假定任意选取的向量代表随直线连续，也没有给出全局连续单位向量选择。
- 本组证明直接处理具体矩阵、射影空间、拓扑和误差。原稿背景中的半代数性可由有限维实坐标下的自伴条件、二阶子式、迹等式和乘法式逐项检查。七个模块未另建半代数集合语法或验证一般 Hardt 定理，也未单独验证微分满射命题。不要据此给这类一般性工作签字。
- $m=1<n$ 时未使用有效模型的符号分量分类。`line_thin_robust_eq` 与分量双射要求 $2\le m$。上层单槽反例针对点态开放性，下层的有效单槽顶点仍为鲁棒点。

## 机验记录

2026-12-22 在 WSL Ubuntu 另建空项目输出目录，复制源码、`lakefile.toml`、`lean-toolchain` 和 `lake-manifest.json`，仅共享固定依赖目录。Lean 4.37.1 的提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，Mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，设置 `LEAN_NUM_THREADS=2`。

1. 以 `StructureCompetition.Symmetric.LineThin` 和 `StructureCompetition.Symmetric.LineSpare` 为两个 Lake 构建目标，从空的本项目产物目录编译全部七个模块及其本地依赖，未出现诊断。
2. 对七个源码文件逐一运行 `lake env lean --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false`，均通过。未发现占位证明、私设公理或仓库检查器列出的禁用词。
3. 临时检查文件逐项运行 `#print axioms`。七文件共 108 个公开 lemma/theorem，计数为 LineSpace 16、LineQuotient 29、LineRaw 19、LineLocus 11、LineThin 12、LineSquare 13、LineSpare 8。检查文件同样以 `--trust=0` 运行。输出顺序、名称和数量均逐项核对，108 项均仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。
4. 用 `lake env leanchecker -v` 显式指定上述七个完整模块名，从导入项重放。七个模块均出现在重放日志且命令成功。机验结束时，七个源码与 Windows 专用工作树逐字节一致。

此记录限于本组模块。全工程根的导入、统一公理表和整库重放由集成审计另行确认。
