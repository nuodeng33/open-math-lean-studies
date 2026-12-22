# Formalization Status — `StructureCompetition.MatrixPolynomial` (`MATRIX-POLYNOMIAL.md`)

- **Toolchain**: `leanprover/lean4:v4.37.1`
- **Mathlib**: `v4.37.1`
- **Scope**: Formalization of P3 (`StructureCompetition/MATRIX-POLYNOMIAL.md`) uniformly over both real symmetric (`𝕜 = ℝ`) and complex Hermitian (`𝕜 = ℂ`) matrices via `[RCLike 𝕜]`.
本页保留交接时的 9 个模块和 52 项审计作为基线。后续扩展的联合结果见 [全局记录](../../../Monograph/FORMALIZATION_STATUS.md)，§§1–2 的[极大闭像](MAXIMAL.zh.md)另有详细分类。

- **Modules (9 files)**:
  1. `StructureCompetition/MatrixPolynomial/MultisetCounting.lean`
  2. `StructureCompetition/MatrixPolynomial/ScalarBranches.lean`
  3. `StructureCompetition/MatrixPolynomial/SharpDegreeBound.lean`
  4. `StructureCompetition/MatrixPolynomial/SpectralLocus.lean`
  5. `StructureCompetition/MatrixPolynomial/MatrixOpenLocus.lean`
  6. `StructureCompetition/MatrixPolynomial/MatrixComponents.lean`
  7. `StructureCompetition/MatrixPolynomial/OperatorNorm.lean`
  8. `StructureCompetition/MatrixPolynomial/Main.lean`
  9. `StructureCompetition/MatrixPolynomial.lean` (umbrella)
  - Audit file: `Audit/AxiomsMatrixPolynomial.lean`
- **Gate 1 (Author-side) verification**:
  - `lake build StructureCompetition.MatrixPolynomial Audit.AxiomsMatrixPolynomial`: exit 0, 0 errors, 0 warnings.
  - `lake env lean --trust=0` on all 10 files: exit 0, 0 warnings.
  - Forbidden-token scan (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `sorryAx`, `extern`, `set_option.*false`): 0 matches.
  - `#print axioms` on all 52 audited declarations: ONLY `[propext, Classical.choice, Quot.sound]`.

## Item-by-Item Statement Ledger

| Source (`MATRIX-POLYNOMIAL.md`) | Mathematical Statement | Lean Declaration | File & Line | Status | Axioms |
| --- | --- | --- | --- | --- | --- |
| §1 Setup | Odd-degree real polynomial `P` with positive leading coefficient, critical points, monotone branches `I_k`, closed ranges `J_k = P(I_k)`, minimal cover number `τ(P)` | `OddPosLeadPoly`, `branch_monotonicity`, `even_numExtr`, `increasing_branches_cover_univ`, `closedRange_covers_univ`, `tau`, `tau_pos` | `ScalarBranches.lean`:420, 599, 685, 741, 748 | 完全证明 | `[propext, Classical.choice, Quot.sound]` |
| §1 Setup | Hermitian matrix space `HermitianMat 𝕜 n` (`𝕜 = ℝ, ℂ`), sorted eigenvalues `sortedEig`, Weyl's inequality, matrix polynomial map `matPoly P`, continuity & surjectivity | `HermitianMat`, `spectral_eq_conj_sortedDiag`, `weyl_ineq`, `continuous_matPoly`, `surjective_matPoly` | `SpectralLocus.lean`:91, 186, 621, 647 | 完全证明 | `[propext, Classical.choice, Quot.sound]` |
| §1 Lemma 1 | Exact open-locus / robust-locus characterization: `openLocus (matPoly P) = robustLocus (matPoly P) = IsSpectralOpen P`, i.e., `A` has no strict local extremum of `P` among its eigenvalues (`∀ i j, sortedEig A i ≠ P.extrPt j`) and no eigenvalue collisions under `P` for distinct eigenvalues (`∀ i j, sortedEig A i ≠ sortedEig A j → P(sortedEig A i) ≠ P(sortedEig A j)`) | `IsSpectralOpen`, `isOpen_isSpectralOpen`, `isSpectralOpen_subset_robustLocus`, `openLocus_matPoly_eq`, `robustLocus_matPoly_eq`, `robustLocus_eq_openLocus_matPoly` | `MatrixOpenLocus.lean`:272, 377, 1076, 1083, 1090 | 完全证明 | `[propext, Classical.choice, Quot.sound]` |
| §1 Lemma 2 | Unitary orbit path-connectedness (via Givens rotations to diagonal unitaries) and path-connectedness of each branch-word fiber | `exists_joined_diagonal_unitary`, `isPathConnected_wordFiber` | `MatrixComponents.lean`:496, 892 | 完全证明 | `[propext, Classical.choice, Quot.sound]` |
| §1 Lemma 2 | Bijection between `ConnectedComponents (robustLocus (matPoly P))` and feasible output words, plus finiteness of components | `componentWord_bijective`, `finite_connectedComponents_matPoly` | `MatrixComponents.lean`:1043, 1072 | 完全证明 | `[propext, Classical.choice, Quot.sound]` |
| §1 Eq. (2) | Exact closed-output formula: `closure (matPoly P '' C_w) = {Y : ∀ i, λ_i(Y) ∈ J_{w(i)}}` | `closedOutput_component_eq` | `MatrixComponents.lean`:1275 | 完全证明 | `[propext, Classical.choice, Quot.sound]` |
| §2 Combinatorics | Minimal interval covers, greedy separation witnesses on `[a, b]` and `ℝ`, monotone-word count `Nat.choose (n + τ - 1) n`, monotone-interval sorting lemma | `exists_minCover`, `greedy_witnesses_Icc`, `greedy_witnesses_univ`, `card_monoWord`, `mem_sorted_word_of_monotone_intervals`, `card_monoWord_le_pow` | `MultisetCounting.lean`:325, 428, 662, 838, 920, 1005 | 完全证明 | `[propext, Classical.choice, Quot.sound]` |
| §2 Eq. (1) | Threshold radius `R₀ > 0` with `tauBall P R 0 = P.tau` for all `R ≥ R₀`, and exact global cover count `K(n, τ) = Nat.choose (n + τ - 1) n` on `Set.univ` | `exists_threshold_radius`, `exact_global_strategy_count` | `Main.lean`:253, 303 | 完全证明 | `[propext, Classical.choice, Quot.sound]` |
| §2 Flagship Main Theorem (Eq. (1), operator norm) | On `Metric.closedBall 0 R` (`tauBall P R 0 = P.tau`): `W_∞ = 0`, `W_j > 0` for `1 ≤ j < K(n, τ)`, `W_j = 0` for `j ≥ K(n, τ)` | `flagship_main_theorem` | `Main.lean`:456 | 完全证明 | `[propext, Classical.choice, Quot.sound]` |
| §2 Flagship Main Theorem (Eq. (1), any norm) | Bilipschitz norm comparison on `hermitianSubmodule 𝕜 n` and exact phase transition for EVERY `N : RealNorm (hermitianSubmodule 𝕜 n)` | `strategyErr_withNorm_bounds`, `W_withNorm_bounds`, `W_inf_withNorm_eq_zero_of_eq_zero`, `flagship_main_theorem_any_norm` | `Main.lean`:103, 146, 204, 509 | 完全证明 | `[propext, Classical.choice, Quot.sound]` |
| §2 Minimality | `stableCore (matPoly P) = robustLocus (matPoly P)`, and unconditional presentation minimality over ALL continuous surjections `q : Q → HermitianMat 𝕜 n` (zero `IsOpenMap` assumption) via `StructureCompetition.StableCore` Theorem 1: `W_inf_target (P ∘ q) K = 0`, `W_R P K j ≤ W_R (P ∘ q) K j`, `W_R P K j ≤ W_M (P ∘ q) K j`, and strict positivity for `1 ≤ j < K(n, τ)` | `stableCore_matPoly_eq_robustLocus`, `flagship_presentation_minimality` | `Main.lean`:615, 627 | 完全证明 | `[propext, Classical.choice, Quot.sound]` |
| §2 Sharp Odd-Degree Bound | Upper bound `τ(P) ≤ (deg P + 1)/2` and `K(n, τ) ≤ Nat.choose (n + (deg P - 1)/2) n`, plus explicit polynomial construction attaining equality for every odd `D = 2r - 1` | `tau_le_half_deg_succ`, `strategyCount_le_degree_bound`, `exists_sharp_odd_poly`, `sharp_strategyCount_degree_bound`, `flagship_degree_bound`, `flagship_sharp_degree_bound` | `ScalarBranches.lean`:753, 777; `SharpDegreeBound.lean`:431, 667; `Main.lean`:687, 691 | 完全证明 | `[propext, Classical.choice, Quot.sound]` |
| §3 Coefficient-Space Stability | Fixed degree, sharp τ, common coefficient neighborhood, operator ball and positive gap for all subthreshold budgets | `sharpPoly_small`, `coefficient_stability`, `sharp_family_stable`, `sharp_open_transition` | [§3 report](STATUS_COEFFICIENTS.zh.md) | [增量盲审通过](P3_BLIND_FINAL.zh.md) | 标准三项子集 |
| §4 Cubic Family & Schatten `t`-Norm | Cubic `P_a(x) = x^3 - 3 a^2 x` has `τ(P_0) = 1`, `τ(P_a) = 2` for `a > 0`; for `2a^3 < n^{-1/t}` (`t ≥ 1`), `n + 1` private unit-sphere targets in Schatten `t`-norm | `cubicPoly_zero_tau`, `cubicPoly_pos_tau`, `schattenNorm`, `cubic_private_schatten_targets` | `ScalarBranches.lean`:812, 845; `OperatorNorm.lean`:915 | 完全证明 | `[propext, Classical.choice, Quot.sound]` |
| §5 Eq. (4) | Exact operator-norm closed-ball error curve: `W_j(B_R) ≤ δ ↔ Nat.choose (n + τ_ball(R, δ) - 1) n ≤ j` | `W_le_iff_ball` | `OperatorNorm.lean`:632 | 完全证明 | `[propext, Classical.choice, Quot.sound]` |
| §5 Eq. (5) | Exact operator-norm sphere error curves: `W_j(S_R) ≤ δ` for `τ_ball = 1` and `W_j(S_R) ≤ δ ↔ Nat.choose (n + τ_ball - 1) n - Nat.choose (n + τ_ball - 3) n ≤ j` for `τ_ball ≥ 2` | `card_sphereMonoWord`, `W_le_sphere_of_tau_eq_one`, `W_le_iff_sphere_of_two_le` | `MultisetCounting.lean`:851; `OperatorNorm.lean`:729, 881 | 完全证明 | `[propext, Classical.choice, Quot.sound]` |
| §5 Block Composition (Combinatorics) | Product formula `∏ b, Nat.choose (n_b + τ_b - 1) n_b` for block-diagonal monotone words | `card_block_monoWords` | `MultisetCounting.lean`:992 | 完全证明 | `[propext, Classical.choice, Quot.sound]` |
| §5 Block Composition (Analytical Map) | Independent product map with maximum operator metric, exact ball and sphere curves | `blockMap_loci`, `block_component_classification`, `block_native_curves` | [§5 report](STATUS_BLOCKS.zh.md) | [增量盲审通过](P3_BLIND_FINAL.zh.md) | 标准三项子集 |

## 第七轮增补

在上述基线外另证 [严格极值、正步稳定核与全空间扩展误差](GLOBAL.zh.md)，含可能的无穷误差和真实表示比较。三次族的所有词、极大闭像、球面私人性、Schatten 精确阈值、算子阈值与误差见 [三次族](CUBIC.zh.md)。[立方根](CUBE.zh.md) 另证一般奇次及保参映射的适当性。[单切分距离](CLIP.zh.md) 记录最近点和双尾公式。这些增补的独立语义审查及盲审不沿用先前结果。

## 第八轮增补

[临界容差](CRITICAL.zh.md) 已给出子族覆盖不变性、端点比较、球、球面、分块和全空间的有限候选结果。[有限菜单](FINITE_MENUS.zh.md) 与 [极限](LIMIT.zh.md) 接通三次族的整条 Schatten 误差优化及零高度情形。两轮共 42 份文件的[独立数学审查](CUBIC_REFEREE.zh.md) 包括空菜单和上层自适应值的量词限制。另等第四关独立复现。
