# P3 §2 极大闭输出与最小覆盖

依据 084c682fdabdd61b3dacb44b6bfecb195a22f322 的 [MATRIX-POLYNOMIAL.md §2](../../MATRIX-POLYNOMIAL.md#2-the-exact-count)，同时补齐 §1 的严格可行性判据。以下声明均以 `StructureCompetition.MatrixPolynomial.` 为前缀。导入 `StructureCompetition.MatrixPolynomial.MaximalGap` 即可使用全部五个模块。

令 $m$ 为按集合去重后的极大标量闭值域数，$\tau$ 为覆盖实线所需的最少标量闭值域数。对实对称或复 Hermitian 矩阵，按集合计数的极大分量闭输出构成反链。其大小为 $\binom{n+m-1}{n}$，从中覆盖全空间只需且至少需要 $\binom{n+\tau-1}{n}$ 个。对 $n\ge1$，两者严格不等当且仅当 $\tau<m$。同一闭值域的多个分支允许对应不同分量，唯一性针对选定代表后的排序词与闭输出集合。

## 原稿与声明

| 原稿结论 | Lean 证明 |
|---|---|
| [极大标量区间](../StructureCompetition/MatrixPolynomial/MaximalRanges.lean) | `ClosedInterval.toSet_subset_iff` 处理无穷端点。`OddPosLeadPoly.mem_maximalScalarRanges_iff`、`OddPosLeadPoly.exists_dominating_range` 和 `OddPosLeadPoly.exists_maximalAlphabet` 保证每个原区间都能扩大到极大区间，按左端点去重排序后，右端点也严格递增。`MaximalAlphabet.subset_iff`、`MaximalAlphabet.ranges_eq`、`MaximalAlphabet.ncard`、`MaximalAlphabet.tau_le` 和 `OddPosLeadPoly.tau_le_maximalScalarRanges` 给出去重与计数。 |
| [严格可行性与固定排序](../StructureCompetition/MatrixPolynomial/MaximalWords.lean) | `isFeasibleWord_iff_exists_strictMono` 把已有可行性定义等价为开值域内的严格递增谱。`exists_strictMono_of_monotone_hi` 和 `MaximalAlphabet.feasible` 包括重复字母。`wordBox_mono`、`wordBox_subset_sort` 和 `MaximalAlphabet.dominates_word` 先扩大区间，再用只依赖字母的同一个排列扩大整个闭输出。 |
| [每个坐标的精确像](../StructureCompetition/MatrixPolynomial/MaximalWords.lean#L112) | 给定第 $i$ 个区间内的 $x$，把常数列 $x$ 逐项截入对应区间，所得对角矩阵的第 $i$ 个有序特征值仍为 $x$。见 `ClosedInterval.clip_of_mem`、`sortedEig_image_wordBox`、`MaximalAlphabet.coordinate_image`。`wordBox_subset_iff` 和 `MaximalAlphabet.output_subset_iff` 只要求左侧排序。`MaximalAlphabet.output_subset_output_iff` 及 `MaximalAlphabet.output_injective` 排除不同排序词的包含或重复。 |
| [实际分量闭像的双向刻画](../StructureCompetition/MatrixPolynomial/MaximalOutputs.lean) | `closure_compOutputs_eq_wordBox` 使用式 (2)。`MaximalAlphabet.exists_component`、`MaximalAlphabet.dominates_component` 和 `MaximalAlphabet.output_mem_maximalClosedOutputs` 关联实际连通分量。`MaximalAlphabet.mem_maximalClosedOutputs_iff_existsUnique`、`MaximalAlphabet.maximalClosedOutputs_eq_range` 给出双射。`closure_compOutputs_mem_maximal_iff` 直接判定原分量是否极大。`MaximalAlphabet.ncard_maximalClosedOutputs` 和 `OddPosLeadPoly.ncard_maximalClosedOutputs` 给出反链大小。 |
| [反链内的最小覆盖](../StructureCompetition/MatrixPolynomial/MaximalCover.lean) | `MaximalAlphabet.exists_minimum_subalphabet` 和 `MaximalAlphabet.minimum_cover_by_words` 从极大字母中选择最小标量覆盖并使用其全部排序词。`global_lower_bound_closed_outputs` 将已有 `exact_global_strategy_count` 的下界转到去重后的任意闭输出族。`OddPosLeadPoly.minimum_cover_maximalClosedOutputs`、`OddPosLeadPoly.sUnion_maximalClosedOutputs` 和 `OddPosLeadPoly.minimum_lt_maximalClosedOutputs_iff` 分别证明最优值、覆盖性和严格差距判据。 |

## 严格差距实例

[MaximalGap.lean](../StructureCompetition/MatrixPolynomial/MaximalGap.lean) 给出额外例证。固定 $p(x)=3x^5-145x^3+1500x$，极值点依次为 $-5,-2,2,5$，对应值为 $1250,-1936,1936,-1250$。三个极大区间为 $(-\infty,1250]$、$[-1936,1936]$、$[-1250,\infty)$，两个半直线已覆盖实线。

`MaximalAlphabet.ofDominating` 和 `MaximalAlphabet.two_le_tau` 分别给出极大字母表的充分条件及标量覆盖下界。`gapQuintic_natDegree`、`gapQuintic_numExtr`、`gapQuintic_tau` 和 `gapQuintic_maximalScalarRanges` 核定这个多项式的参数。`gapQuintic_counts` 证明极大闭输出有 $\binom{n+2}{2}$ 个，最小覆盖有 $n+1$ 个。`gapQuintic_ratio` 用整数恒等式给出比值 $(n+2)/2$。`gapQuintic_unbounded` 证明只改变矩阵阶数即可使比值超过任意给定自然数。该例不要求固定阶数下的比值无界。

## 验证范围

五个模块按 `MaximalRanges`、`MaximalWords`、`MaximalOutputs`、`MaximalCover`、`MaximalGap` 顺序依赖，首个模块仅导入原工程的 `MatrixPolynomial.Main`。独立工程使用 Lean 4.37.1 和 mathlib 提交 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。五个源文件均以 `--trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false` 通过，并经 `leanchecker` 逐模块回放。单独检查的 45 个公开证明、10 个私有引理和 6 个公开定义只使用 `propext`、`Classical.choice`、`Quot.sound`。这些检查覆盖本节增补，整书的联合审计由总入口另行记录。
