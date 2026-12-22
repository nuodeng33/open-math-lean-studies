# §4　矩阵立方与参数族的适当性

核对原文 `084c682f` 的 `MATRIX-POLYNOMIAL.md` 第 3–10、183、199–203 行。新文件位于 `StructureCompetition/MatrixPolynomial/`，声明统一在 `StructureCompetition.CubicMenus` 内，沿用 `OddPosLeadPoly.cubicPoly`、`HermitianMat` 与 `matPoly`。标量域取 `RCLike`，包括实对称与复 Hermitian 两种情形。

## 固定参数与保留参数

`CubeProper.lean` 的 `cubicPoly_val` 将矩阵求值展开为 $F_a(A)=A^3-3a^2A$。`abs_eval_sortedEig_le_opNorm` 在原矩阵的单位特征向量上估计 $|p(\lambda_i(A))|\le\|p(A)\|_{\rm op}$，无需假设变换后的特征值仍按原序排列。由标量多项式两端的极限和有限维紧性，`isProperMap_matPoly` 对所有正首项奇次多项式成立。`isProperMap_cubicPoly`、`range_cubicPoly` 分别给出每个参数的适当性和全空间实际像。

当 $|x|>2|a|+1$ 时 $x^2-3a^2\ge1$，故 $|x|\le|x^3-3a^2x|$。`cubicPoly_norm_bound` 给出与矩阵阶数无关的界
\[
\|A\|_{\rm op}\le\max(2|a|+1,\|F_a(A)\|_{\rm op}).
\]
`isProperMap_cubicFamily` 证明 $(a,A)\mapsto(a,F_a(A))$ 适当，另有联合连续性和满射性。`isCompact_cubic_solutions` 对任意紧参数集 $S$ 和紧目标集 $K$ 给出 $\{A:\exists a\in S,\ F_a(A)\in K\}$ 紧。`cubic_subsequence` 说明 $a_i\to a_0$、$F_{a_i}(A_i)\to Y$ 时存在原像子列收敛到满足 $F_{a_0}(B)=Y$ 的矩阵 $B$。

不保留参数且允许其无界会失去适当性。对 $n\ge1$，取 $a>0$ 及 $A=\sqrt3aI$ 即有 $F_a(A)=0$，而 $\|A\|_{\rm op}$ 可任意大。`cubic_unbounded_zero_fiber` 和 `not_isProperMap_cubic_forget_parameter` 分别给出该反例与相应否定定理。

## 零参数的全局结论

`CubeHomeomorph.lean` 以标量严格递增排除局部极值与碰撞。唯一分支上的谱重构给出单射，已有满射与适当映射的闭映射性质给出全局同胚 `cubeHomeomorph`。`cubeHomeomorph_val` 对应 $A\mapsto A^3$，`cube_continuous_inverse` 给出连续 $g$ 及 $A^3=Y\iff A=g(Y)$，覆盖奇异和重特征值矩阵。`cubic_tendsto_cubeRoot` 还证明，若 $a\to0$ 且 $F_a(A)\to Y$，则 $A\to g(Y)$。这里允许任意滤子，原像选择不必连续。

`cube_robustLocus_eq_univ`、`cube_stableCore_eq_univ` 将两个集合都识别为全空间。`cube_subsingleton_components` 和 `cube_one_strategy` 给出唯一真实分量，实际像已经覆盖全空间。`cube_W_R_eq_zero` 与 `cube_W_M_eq_zero` 对任意非空紧测试集及所有 $j\ge1$ 给出原表示两类误差均为零。该结论没有要求所有连续满射表示逐一保持同一误差。

## 独立核验

在私有 WSL 副本上以 `p3coeff-lean.tar` 为源码基线，复用已有依赖，单线程执行。Lean 4.37.1，编译器提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 提交 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。

- 两个新模块分别以 `lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false` 编译通过，无诊断。
- 独立导入并逐一对 27 个公开定理和 2 个定义执行 `#print axioms`，依赖均限于 `propext`、`Classical.choice`、`Quot.sound`。
- `lake env leanchecker -v StructureCompetition.MatrixPolynomial.CubeProper StructureCompetition.MatrixPolynomial.CubeHomeomorph` 逐个从导入重放，两模块均通过。此次仅核验这两个新模块，整包集成另计。

| 文件 | SHA-256 |
| --- | --- |
| `CubeProper.lean` | `78145887bd40d7807b74b96d1dd9a9b9d3eb7d2f0ef8fd359a14c4467357dc1f` |
| `CubeHomeomorph.lean` | `341e9269a433892c32597b57cd2e03830ffd68906ccc260208fbc17fde5aacbd` |
