# 矩阵多项式的微分判据、两种符号和独立分块

[原稿](../../MATRIX-POLYNOMIAL.md) 取 `084c682fdabdd61b3dacb44b6bfecb195a22f322`，Git blob `cc306717216c5051133db8f64f57b5c326466eb5`。下列声明省略前缀 `StructureCompetition.MatrixPolynomial.`。用实线性空间上的微分同时处理实对称矩阵和复 Hermitian 矩阵。

## 08-P3-D　第一节和第六节的比较

选酉特征基，在实数情形即正交特征基。记 $A$ 的特征值为 $λ_i$，方向 $H$ 在该基下的矩阵元为 $h_{ij}$。微分的第 $(i,j)$ 项是 $p[λ_i,λ_j]h_{ij}$。其中两值不等时取差商，两值相等时取 $p'(λ_i)$，包括重特征值对应的非对角项。

1. [DifferentialFrame](../StructureCompetition/MatrixPolynomial/DifferentialFrame.lean) 的 `slope_step` 处理乘以自变量后的差商。特征基的选择仅在待求导的基点进行。
2. [DifferentialFormula](../StructureCompetition/MatrixPolynomial/DifferentialFormula.lean) 的 `raw_differential`、`real_differential` 先用多项式递推求出矩阵值导数，再把值域限制在 Hermitian 实子空间。没有对特征向量的选取求导。
3. [DifferentialCriterion](../StructureCompetition/MatrixPolynomial/DifferentialCriterion.lean) 的 `regular_iff_slopes`、`regular_iff` 给出可逆性判据。每个谱点导数非零，且不同谱点的像互异，两项合起来充要。一个零差商对应一个非零 Hermitian 核方向。
4. `regular_implies_open`、`simple_open_iff_regular` 与原逐点开放判据对照。只要求谱点上的驻点二阶导数都非零即可得到双向等价。`cube_open_singular` 对每个正阶展示 $A=0$、$p(x)=x^3$，此点属于逐点开放集、稳健集和稳定核，但微分奇异。

## 08-P3-S、08-P3-G　导言至第五节

- [两种首项符号](LEADING_SIGN.zh.md) 从奇次实多项式的实际求值恢复原分量、词序和闭输出。见 `OddRealPoly.evaluate_val`、`OddRealPoly.word_bijective`、`OddRealPoly.closed_output`、`OddRealPoly.exact_count`、`OddRealPoly.global_curve`。各球及球面曲线取算子范数。任意实范数的严格误差结论见同一记录。
- [取等值域和系数稳定性](SHARP_RANGES.zh.md) 包括 `sharp_descents_ordered`、`sharp_descent_eq`、`sharp_private_stability`、`sharpPoly_private_neighborhood`。以升支独有点作为统一见证，邻域在全系数空间内开。参数小于 $1/4$ 保证极值点的顺序，覆盖数达到次数上界使用充分小正参数。以 $r=3$、$ε=6/25$ 为例，有理数复算给出第二极小值减第一极大值为 $-6635543/292968750$。此时首尾升支已经覆盖实线。此例的复算脚本与一般命题的 Lean 证明分别列出。

## 08-P3-B5　独立有序的矩阵块

[BlockAnalytic](../StructureCompetition/MatrixPolynomial/BlockAnalytic.lean) 的 `polynomialMatrix_analytic`、`realMatrix_analytic`、`block_analytic` 给出每个基点的实解析性。`block_derivative` 和 `block_regular_iff` 证明逐块求导和逐块判定可逆性。这里是各块实际矩阵空间的有限乘积。

[BlockSigns](../StructureCompetition/MatrixPolynomial/BlockSigns.lean) 的 `signed_block_analytic` 允许各块独立选择奇次实多项式及首项符号。`signed_block_loci`、`signed_block_curves` 把原映射上的集合与计数接回逐块等距变换。所有块共用底域，块间取算子范数的最大值。块集非空且有限，各阶 $n_i≥1$，半径 $R>0$，容差 $δ≥0$，预算 $j≥1$。记 $τ_i$ 为第 $i$ 块标量扩张闭区间覆盖 $[-R,R]$ 的最少数。

* 闭球上两种误差均至多 $δ$ 当且仅当 $j≥K$，其中 $K=∏_i\binom{n_i+τ_i-1}{n_i}$。
* 球面上阈值为 $K-∏_i B_i$，若 $τ_i≤2$ 则 $B_i=0$，否则 $B_i=\binom{n_i+τ_i-3}{n_i}$。

## 验收范围

18 个新增模块包含 114 条公开定理或引理，已并入 [239 模块验证报告](../../../Monograph/lean-audit.json)。见[数学复审及有理数实验](MATRIX_FINAL_SUPPLEMENT_REFEREE.zh.md)、[复算脚本](matrix_final_supplement.py)和[独立空目录复验](MATRIX_FINAL_SUPPLEMENT_BLIND.zh.md)。后三者分别核查原稿量词、有限例和公开导入。对任意表示的稠密性仍按一般半代数理论的依赖记录，不从连续满射直接推出。
