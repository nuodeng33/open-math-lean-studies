# P2 原始矩形网络与原生菜单审计

本记录对应研究快照 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。下表行号相对 `StructureCompetition/`。Lean 声明均位于 `StructureCompetition.RankOneAtom`。原始网络保留每槽的实权和整列向量，沿用 `RawAndQuotient.lean` 的 `Raw`、`rawMap`、`collapse` 和 `raw_full_rank_iff`。标量域统一用 `[RCLike 𝕜]`，包括实对称与复 Hermitian。

| 原稿 | Git blob | 采用的定义或命题 |
|---|---|---|
| `SYMMETRIC.md` | `2674247e30747a8024a8df0cd427c6ca4731fac2` | 第 23–86 行的有效分量，第 88–100、126–138 行的原始模型，第 154–157 行的严格差距，第 159–189 行的稳定菜单，第 193–228 行的误差 |
| `INTRINSIC.md` | `57c3bad8c474253b1fd44d203bd9680b10120c75` | 第 10–34 行的菜单，第 44–72 行的相对开放与策略，第 142–148 行的全范数判据 |
| `STABLE-CORE.md` | `89fcbe5d9afef8eb48f036743405b1e89a53e655` | 第 8–46 行的两种菜单与稳定限制 |

## 结论与复用接口

| 编号 | 假设与可核对的结论 | 主要 Lean 声明及依赖 |
|---|---|---|
| P2-S06-R1 | $m\le n$。当所有权非零，逐点开放迫使输出秩为 $m$，允许输入存在零列。一般情形的鲁棒开放迫使全部列线性无关。 | `raw_open_full_rank_of_weights_ne`、`raw_robust_independent`。使用 `closure_stratum`、`saturated_inertia`、`fillWeights` |
| P2-S06-R2 | $m<n$。鲁棒开放等价于列独立且每个权非零，也等价于输出秩为 $m$。独立列中有零权时，逐点开放就已失败。 | `raw_slot_section`、`collapse_section`、`raw_full_rank_robust`、`raw_thin_inactive_not_open`、`raw_thin_robust_iff`、`raw_thin_robust_iff_full_rank`。使用 `pivot_recovers_atom`、`full_rank_open`、`raw_range_eq_span` |
| P2-S06-R3 | $2\le m<n$。有序符号词恰给出 $2^m$ 个道路连通分量。每个分量的精确像为秩 $m$ 的对应惯性层，闭像为 $B_p$。与有效分量逐一对应，正向与反向集合等式均成立。 | `rawWordFiber_pathConnected`、`raw_thin_component_classification`、`raw_thin_component_count`、`raw_thin_components`。使用 `common_outside`、`replace_independent`、`word_constant`、`component_classification` |
| P2-S06-R4 | $2\le m<n$。不同闭像共 $m+1$ 个。任意限制在分量闭包内的稠密细化至少有 $m+1$ 个标签，存在同样大的分量菜单稠密覆盖。 | `raw_thin_outputs_eq_signatures`、`raw_thin_distinct_outputs`、`raw_thin_dense_lower_bound`、`raw_thin_dense_upper_bound`。使用 `private_signature` 和有效模型上下界 |
| P2-S06-R5 | $2\le m<n$。原始网络与有效模型对每个正菜单容量和自适应误差相等。任意实范数、任意相同测试集均适用。 | `menu_errors_of_range_eq`、`raw_thin_errors`、`raw_thin_native_menus`、`raw_thin_native_norm`。有限 Schatten 范数严格差距见 `raw_thin_schatten_gap` |
| P2-S08-N1 | 改变输出范数后重新计算开放点、鲁棒域、稳定核心与分量。原生 `W_R` 和 `W_M` 接口分别等于对应分量闭像族的新范数菜单。有效模型 $n\ge2$、任意正菜单容量下，稳定误差等于自适应目标误差。 | `glaeserStep_post_homeomorph`、`robust_norm_menus`、`stable_norm_menus`、`adaptive_norm_target`、`stable_native_norm`。使用 `RealNorm.equiv_ambient`、`stable_menu_any_norm` |
| P2-S09-N2 | $n\ge2,m\ge1$。在实际有效模型上同时给出单槽、中间预算、冗余槽的 `W_inf_R`、`W_R`、`W_inf_M`、`W_M` 关系。有限 Schatten 范数的单策略严格差距恰发生在 $2\le m\le n$。 | `effective_native_summary`、`effective_native_schatten`、`effective_native_schatten_gap_iff`。使用 `one_all_menus`、`component_errors`、`spare_all_menus` |
| P2-S10-N3 | $n\ge2,m\ge1,j\ge1$。算子范数下自适应误差在 $m<n$ 时为一，其余为零。容量 $j$ 的误差在 $m<n$ 或 $m=n$ 且 $j\le n$ 时为一，其余为零。 | `opNormHerm_eq_euclidean`、`opNormHerm_eq_l2Operator`、`effective_matrix_opNorm`、`raw_thin_matrix_opNorm`。使用标准正交特征基、`opNorm_m_eq_n_omitting_signature` 和等距转移 |
| P2-S10-N4 | 同上。严格优势对每一个实范数均成立，当且仅当 $m=n$ 且 $j\le n$。这是原文单策略情形结合私有签名与内在理论定理 3 的推论。 | `square_short_menus_gap`、`effective_native_square_threshold`、`effective_native_every_norm_gap_iff`。使用 `theorem3_norm_robust_strict_advantage`、`private_signature` |

## 数学核对

1. 固定所有非零权的符号，在该邻域内每个满秩提升都具有相同正指数。设当前惯性为 $(a,b)$。满秩正指数分别为 $a$ 和 $m-b$ 的两层都在当前目标附近出现。若逐点开放，两数必须相等，故 $a+b=m$。对鲁棒开放点只把零权改成小正数，所有列原封不动。即使原列为零，论证也适用，省去构造非零列扰动的步骤。
2. 给定活跃槽 $(a,v)$，取 $v_i\ne0$ 和 $b=a\overline{v_i}$。对附近原子 $X$ 取列 $b^{-1}Xe_i$，取权 $|b|^2/(e_i^*Xe_i)$。基点完全恢复原权和列，包括复相位。有限槽相乘给出通过原始参数的局部右逆。未假定 `atomDir` 连续。
3. 在 $m<n$ 的独立标架外选固定方向 $w$。附加 $w$ 后的独立性在一个邻域中保持。把一个零权槽的列替换成 $w$ 不影响原输出，再把所有零权填成 $t>0$。所得满秩输出趋于原目标且像含 $w$。任何原邻域中的提升都会把 $w$ 放进其列空间，矛盾。此步明确使用严格不等式，未把结论延伸到方阵。
4. 两个同词标架可逐槽同步。每一步选同时避开两个完整列空间的向量，两边都沿直线移动到同一列，同号权沿区间插值。原始向量在路径终点本身相同。该证明无需将 $v$ 与 $-v$ 等同。`m=1` 的有效模型有经过零点的一条连通锥，分量双射只在 $2\le m<n$ 声明。
5. 菜单误差转移对有限集合取像并去重，标签数只会降低。两个方向给出相同可达误差集合。换范数时先用输出同胚搬运每个相对邻域及 Glaeser 步，再用该范数下的距离求误差。`Matrix.Norms.L2Operator` 仅在算子模块的相应结论局部启用。其范数等式的上界用 Parseval 恒等式，下界取首末特征向量。
6. `raw_errors_of_full_output`、`raw_native_full` 为共用蕴含。两者需要某一真实分量闭像为全空间的见证。方阵、过完备原始网络以及无定向直线商的存在性和分类由相应独立模块处理。本记录不据此签署这些部分。

## 实测与验收边界

2026-12-22 在 WSL 独立项目中从空的本项目编译目录开始，复用固定的外部依赖和 Mathlib 缓存。确认编译器为 Lean 4.37.1，提交 `6be762c4573d467cf3159beda61a8e74cc269a36`。逐一比对 `lake-manifest.json` 中全部九个依赖的实际 Git HEAD，其中 Mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。

| 模块 | 公开证明 | 该模块实测 |
|---|---:|---|
| `RawThin` | 19 | 构建、严格检查、导入环境重放通过 |
| `RawThinErrors` | 5 | 同上 |
| `RawThinComponents` | 18 | 同上 |
| `RawThinNative` | 19 | 同上 |
| `RawThinNativeSummary` | 13 | 同上 |
| `RawThinNativeOperator` | 7 | 同上 |

每份文件通过 `lake build`、`lake env lean --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false`、`lake env leanchecker --verbose` 按模块重放。用仓库 `verify.py` 的声明提取和结果校验逻辑在隔离目录生成临时检查文件并逐条运行 `#print axioms`。81 个公开定理和引理的依赖均恰为 `propext`、`Classical.choice`、`Quot.sound`。六份文件均通过同一脚本的受限词检查，隔离目录与 Windows 源文件 SHA-256 一致。

在 `StructureCompetition/Lean/` 下可单独重建上述依赖链。全根模块与正式审计清单以联合检查记录为准。

```bash
export LEAN_NUM_THREADS=2
lake build StructureCompetition.Symmetric.RawThinNativeOperator
for m in RawThin RawThinErrors RawThinComponents RawThinNative RawThinNativeSummary RawThinNativeOperator
do
  lake env lean --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false "StructureCompetition/Symmetric/$m.lean" || exit 1
  lake env leanchecker --verbose "StructureCompetition.Symmetric.$m" || exit 1
done
```

此记录属于实现者的语义自查和局部内核验收。`leanchecker` 按导入环境重放项目声明，未从空环境重放外部依赖。未执行独立盲审。
