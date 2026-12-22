# Blind Review Report (Gate 4) — `MatrixPolynomial`

- **Date**: 2026-12-22 (UTC+8)
- **Reviewer Role**: Blind Reviewer (Gate 4)
- **Methodology**: Strictly blind. No manuscript, status report, referee report, or author prose was read. All 10 `.lean` files for `MatrixPolynomial` (plus transitive P0 dependencies) were copied to `/tmp/blind-matrixpoly/` and stripped of all comments (`/-- ... -/`, `/- ... -/`, `-- ...`) prior to inspection. All judgments below are derived solely from formal Lean 4.37.1 types, definitions, theorem statements, and independent kernel verification.
- **Verdict**: **PASS** (0 blocking issues)

---

## 1. Independent Kernel, Forbidden-Token, and Axiom Verification

Executed read-only inside `/workspace/monograph-lean437/` with `lake env lean --trust=0`:

| File | `--trust=0` Result | Warnings / Errors |
|---|---|---|
| `StructureCompetition/MatrixPolynomial/MultisetCounting.lean` | **PASS** | 0 |
| `StructureCompetition/MatrixPolynomial/ScalarBranches.lean` | **PASS** | 0 |
| `StructureCompetition/MatrixPolynomial/SharpDegreeBound.lean` | **PASS** | 0 |
| `StructureCompetition/MatrixPolynomial/SpectralLocus.lean` | **PASS** | 0 |
| `StructureCompetition/MatrixPolynomial/MatrixOpenLocus.lean` | **PASS** | 0 |
| `StructureCompetition/MatrixPolynomial/MatrixComponents.lean` | **PASS** | 0 |
| `StructureCompetition/MatrixPolynomial/OperatorNorm.lean` | **PASS** | 0 |
| `StructureCompetition/MatrixPolynomial/Main.lean` | **PASS** | 0 |
| `StructureCompetition/MatrixPolynomial.lean` | **PASS** | 0 |
| `Audit/AxiomsMatrixPolynomial.lean` | **PASS** | 0 |

- **Forbidden-token scan** across all 10 comment-stripped files (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `extern`, `opaque`, `set_option.*false`): **0 hits**.
- **Axiom audit** (`Audit/AxiomsMatrixPolynomial.lean`): All **51** audited theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

---

## 2. Definitional Fidelity Audit

Every key definition was inspected directly from its formal Lean term and verified against standard mathematical meaning:

- **`ClosedInterval` & `enlarge`** (`MultisetCounting.lean`): Pairs `(lo, hi) : EReal × EReal` with `lo ≤ hi`, `lo < ⊤`, `⊥ < hi`, representing nonempty closed intervals in `ℝ` (bounded, half-infinite, or `ℝ`). `enlarge I δ hδ` shifts `lo` by `-δ` and `hi` by `+δ` in `EReal` (leaving `⊥` and `⊤` fixed), and `mem_enlarge_iff` verifies the exact characterization `I.lo ≤ x + δ ∧ x - δ ≤ I.hi`. No `EReal` coercion trap.
- **`OddPosLeadPoly` & `tau`** (`ScalarBranches.lean`): Real polynomial `p : ℝ[X]` with `Odd p.natDegree` (hence `natDegree ≥ 1`) and `0 < p.leadingCoeff`. Local extrema are collected via Mathlib's `IsLocalExtr P.p.eval` (genuinely excluding inflection points such as `0` for `x^3`, confirmed by `cubicPoly_zero_tau : (cubicPoly 0).tau = 1`). `closedRange k` gives the closed range of each of the `numExtr + 1` strictly monotone open branches, and `tau P` is `minCoverCount P.closedRange Set.univ`, the minimum number of closed branch ranges covering `ℝ`.
- **`HermitianMat 𝕜 n`, `sortedEig`, `matPoly`** (`SpectralLocus.lean`):
  - `HermitianMat 𝕜 n := { A : Matrix (Fin n) (Fin n) 𝕜 // A.IsHermitian }` parameterized by `[RCLike 𝕜]`, unifying real symmetric (`𝕜 = ℝ`) and complex Hermitian (`𝕜 = ℂ`) matrices.
  - `sortedEig A : Fin n → ℝ` extracts the ascendingly sorted real eigenvalues (`sortedEig_monotone`) from `A.2.eigenvalues₀` via `Fin.revPerm`.
  - `open scoped Matrix.Norms.L2Operator` is opened consistently across all five matrix files (`SpectralLocus`, `MatrixOpenLocus`, `MatrixComponents`, `OperatorNorm`, `Main`), so `‖·‖`, `Metric.closedBall 0 R`, `Metric.sphere 0 R`, and `strategyErr` uniformly use the genuine `L²` operator norm (confirmed by `opNorm_le_iff`: `‖A.1‖ ≤ r ↔ ∀ i, |sortedEig A i| ≤ r`).
  - `matPoly P A` is literally `Polynomial.aeval A.1 (P.p.map (algebraMap ℝ 𝕜))`, proven Hermitian.
- **`tauBall`** (`OperatorNorm.lean`): `minCoverCount (enlargedRanges P δ hδ) (Set.Icc (-R) R)`, the minimum number of `δ`-enlarged closed branch ranges covering `[-R, R]`.
- **`schattenNorm t Y`** (`OperatorNorm.lean`): `(∑ i : Fin n, |sortedEig Y i| ^ t) ^ (1 / t)`. For Hermitian matrices, singular values equal `|λ_i|`, so for `1 ≤ t` this is the exact Schatten `t`-norm.
- **`RealNorm`, `WithNorm`, `hermitianSubmodule`, `withHermitianNorm`** (`NormRobustness.lean`, `Main.lean`): `RealNorm X` is a genuine real vector-space norm (triangle inequality, absolute homogeneity, definiteness). `hermitianSubmodule 𝕜 n` is the real subspace of Hermitian matrices with an isometric equivalence `toHermitianSubmodule : HermitianMat 𝕜 n ≃ᵢ hermitianSubmodule 𝕜 n`, and `withHermitianNorm N` transports `HermitianMat 𝕜 n` into `WithNorm N` (equipped with the norm `N`).
- **`openLocus`, `robustLocus`, `W`, `W_inf`** (P0 `Basic.lean`, `OpenLocus.lean`, `Components.lean`): Standard definitions—`openLocus f` is the set of points where `f` is locally open into `closure (range f)`; `robustLocus f := interior (openLocus f)`; `strategyErr S h x := infDist x (closure (S h))`; `W S K j` is the infimum over nonempty menus `T` of size `≤ j` of `sup_{x ∈ K} min_{h ∈ T} strategyErr S h x`; `W_inf S K` is `sup_{x ∈ K} infDist x (closure (⋃ h, S h))`.

---

## 3. Vacuity, Edge-Case, and Underflow Audit

- **`ℕ` subtraction underflow**:
  - `n + P.tau - 1`: Safe for all `n : ℕ` (including `n = 0`) since `tau_pos : 1 ≤ P.tau`. When `n = 0`, `Nat.choose (0 + τ - 1) 0 = 1`, matching the single connected component of the singleton space `HermitianMat 𝕜 0`.
  - `n + tauBall P R δ hδ - 1`: Safe since `tauBall_pos` gives `0 < tauBall P R δ hδ` whenever `0 < R`.
  - `Nat.choose (n + τ - 1) n - Nat.choose (n + τ - 3) n`: Under `2 ≤ τ`, safe for all `n ≥ 1` (when `τ = 2`, `n + 2 - 3 = n - 1 < n`, so the second binomial coefficient is `0`, giving `n + 1`; even for `n = 0, τ = 2`, `1 - 1 = 0` matches the empty `SphereMonoWord 0 2`).
  - `(P.p.natDegree - 1) / 2`: Safe since `Odd P.p.natDegree` implies `natDegree ≥ 1`.
  - `2 * r - 1`: Safe under `1 ≤ r`.
- **Sphere nonemptiness**: `W_le_iff_sphere_of_two_le` and `W_le_sphere_of_tau_eq_one` properly require `hn : 1 ≤ n` (avoiding the degenerate empty sphere in `HermitianMat 𝕜 0` for `R > 0`).
- **Threshold radius existence**: The hypothesis `htau : tauBall P R 0 le_rfl = P.tau` in the flagship theorems is explicitly shown to be satisfiable for every `P : OddPosLeadPoly` by `exists_threshold_radius`, which produces `R₀ > 0` such that `tauBall P R 0 le_rfl = P.tau` for all `R ≥ R₀`.
- **Schatten target satisfiability**: In `cubic_private_schatten_targets`, for any `n ≥ 1` and `t ≥ 1`, `n ^ (-(1 / t)) > 0`, so choosing `0 < a < (n ^ (-(1 / t)) / 2) ^ (1 / 3)` satisfies all hypotheses.

---

## 4. Independent Mathematical Reconstruction of Main Results

1. **`MultisetCounting.lean`**:
   - `exists_minCover`, `greedy_witnesses_Icc`, `greedy_witnesses_univ`: For any finite family of closed intervals covering `[a, b]` (or `ℝ`) with minimum cover size `τ`, there exist `τ` strictly increasing witness points no two of which lie in a common interval (and for `[a, b]`, hitting `a` at index `0` and `b` at index `τ - 1` when `τ ≥ 2`).
   - `card_monoWord`, `card_sphereMonoWord`, `card_block_monoWords`, `card_monoWord_le_pow`: Exact stars-and-bars count `|MonoWord n τ| = C(n + τ - 1, n) ≤ τ^n`, exact sphere-word count `C(n + τ - 1, n) - C(n + τ - 3, n)` for `τ ≥ 2`, and product formula across blocks.
   - `mem_sorted_word_of_monotone_intervals`: Sorting lemma—if intervals are monotone in both endpoints and `λ` is monotone, any pointwise covering word can be replaced by a monotone word.

2. **`ScalarBranches.lean`**:
   - For any odd-degree real polynomial `P` with positive leading coefficient: `numExtr` is even (`even_numExtr`); branches alternate strictly increasing on even indices and strictly decreasing on odd indices (`branch_monotonicity`); the increasing branches alone cover `ℝ` (`increasing_branches_cover_univ`); hence `1 ≤ P.tau ≤ (deg P + 1) / 2` (`tau_pos`, `tau_le_half_deg_succ`) and `C(n + P.tau - 1, n) ≤ C(n + (deg P - 1) / 2, n)` (`strategyCount_le_degree_bound`).
   - Cubic benchmark `x^3 - 3 a^2 x`: `τ = 1` at `a = 0` (`cubicPoly_zero_tau`) and `τ = 2` for `a > 0` (`cubicPoly_pos_tau`).

3. **`SharpDegreeBound.lean`**:
   - `exists_sharp_odd_poly`, `sharp_strategyCount_degree_bound`: For every `r ≥ 1`, constructs an explicit odd-degree polynomial `P` of degree `2r - 1` with `P.tau = r`, proving the degree bound `C(n + (D - 1) / 2, n)` is sharp for all odd degrees `D ≥ 1` and all matrix sizes `n`.

4. **`SpectralLocus.lean`**:
   - Unified real/complex Hermitian spectral theorem (`spectral_eq_conj_sortedDiag`), Weyl's eigenvalue perturbation inequality `|λ_i(A) - λ_i(B)| ≤ ‖A - B‖_op` (`weyl_ineq`), and continuity/surjectivity of `matPoly P` (`continuous_matPoly`, `surjective_matPoly`).

5. **`MatrixOpenLocus.lean`**:
   - `openLocus_matPoly_eq`, `robustLocus_matPoly_eq`, `robustLocus_eq_openLocus_matPoly`: Exact characterization `robustLocus (matPoly P) = openLocus (matPoly P) = { A | IsSpectralOpen P A }`—i.e., matrices having no eigenvalue at a local extremum of `P` and no two distinct eigenvalues colliding under `P` (repeated eigenvalues are properly permitted).

6. **`MatrixComponents.lean`**:
   - `exists_joined_diagonal_unitary`, `isPathConnected_wordFiber`: Uses Givens rotations to connect any unitary matrix to a diagonal unitary, proving each feasible output-word fiber in `robustLocus (matPoly P)` is path-connected.
   - `componentWord_bijective`, `finite_connectedComponents_matPoly`: Exact bijection between connected components of `robustLocus (matPoly P)` and feasible output words `IsFeasibleWord P w`, implying finiteness.
   - `closedOutput_component_eq`: Exact spectral-box formula—the closure of the image of component `c` under `matPoly P` is `{ Y | ∀ i, λ_i(Y) ∈ P.closedRange (componentWord P c i) }`.

7. **`OperatorNorm.lean`**:
   - `W_le_iff_ball`: For all `R > 0, δ ≥ 0, j ≥ 1`, `W (compOutputs P) (B_op(0, R)) j ≤ δ ↔ C(n + tauBall P R δ - 1, n) ≤ j`.
   - `W_le_iff_sphere_of_two_le`, `W_le_sphere_of_tau_eq_one`: Exact operator-norm sphere error characterization for `n ≥ 1`: for `tauBall ≥ 2`, `W ≤ δ ↔ C(n + tauBall - 1, n) - C(n + tauBall - 3, n) ≤ j`; for `tauBall = 1`, `W ≤ δ` for all `j ≥ 1`.
   - `cubic_private_schatten_targets`: For `P(x) = x^3 - 3 a^2 x` with `0 < 2 a^3 < n^(-1/t)` (`n ≥ 1, t ≥ 1`), constructs `n + 1` targets on the unit Schatten `t`-sphere that are each attainable by some component's closure yet pairwise incompatible within any single component.

8. **`Main.lean`**:
   - `exact_global_strategy_count`: Globally over `Set.univ`, the minimum number of robust-locus components whose closed outputs cover `HermitianMat 𝕜 n` is exactly `C(n + P.tau - 1, n)`.
   - `flagship_main_theorem`: On `K = B_op(0, R)` with `tauBall P R 0 = P.tau`, proves `W_inf = 0`, `W > 0` for `1 ≤ j < C(n + P.tau - 1, n)`, and `W = 0` for `j ≥ C(n + P.tau - 1, n)`.
   - `flagship_main_theorem_any_norm`: Extends the exact same `W_inf = 0` and phase-transition threshold `C(n + P.tau - 1, n)` to **any** real norm `N` on `hermitianSubmodule 𝕜 n` (note: the compact target set `KN` is the image of `B_op(0, R)` under `withHermitianNorm N`, while all approximation errors `W`, `W_inf` are measured in the arbitrary norm `N`).
   - `flagship_presentation_minimality`: For any continuous, open, surjective reparameterization `q : P' → HermitianMat 𝕜 n`, the reparameterized map `matPoly P ∘ q` still has `W_inf = 0` and `W > 0` for all `1 ≤ j < C(n + P.tau - 1, n)` (appropriately not claiming `W = 0` above the threshold, since `q` may split components).
   - `flagship_degree_bound` & `flagship_sharp_degree_bound`: Clean top-level exports of the universal upper bound `C(n + (D - 1)/2, n)` and its sharpness for every odd degree `D = 2r - 1 ≥ 1`.

---

## 5. Verdict

**PASS.** Zero blocking issues, zero vacuous hypotheses, zero definitional traps, zero forbidden tokens, 10/10 files passing `lake env lean --trust=0`, and 51/51 audited theorems depending strictly on `[propext, Classical.choice, Quot.sound]`.


---

## Re-verification Addendum (Gate 4 Blind Review, 2026-12-22, UTC+8)

**Scope**: updated StructureCompetition/MatrixPolynomial/Main.lean and Audit/AxiomsMatrixPolynomial.lean.
**Protocol**: Both files were copied to /tmp/blind-matrixpoly-v2/ and stripped of all comments before reading. Definitions imported from StructureCompetition/StableCore/ were inspected from comment-stripped .lean sources only. No markdown, status, or referee file was read.
**Addendum verdict**: **PASS** (0 blocking issues; 1 non-blocking observation)

### A. Kernel, tokens, axioms
- lake env lean --trust=0 on Main.lean and Audit/AxiomsMatrixPolynomial.lean: **PASS**, 0 errors, 0 warnings. All 9 P3 .lean files also pass --trust=0.
- Forbidden tokens (sorry, admit, axiom, unsafe, implemented_by, native_decide, partial, extern, opaque, set_option.*false) in the comment-stripped P3 files: **0 hits**.
- Axiom audit: **52** #print axioms outputs, **52/52** are exactly [propext, Classical.choice, Quot.sound]. No sorryAx, no ofReduceBool.
- Compared with the previous blind copy (ignoring whitespace), the other 7 P3 modules are **unchanged**. In Main.lean, the only substantive changes are the new import StructureCompetition.StableCore, the new theorem stableCore_matPoly_eq_robustLocus, and the rewritten flagship_presentation_minimality.

### B. stableCore_matPoly_eq_robustLocus
Statement: for all 𝕜 [RCLike 𝕜], n : ℕ, P : OddPosLeadPoly, stableCore (matPoly P) = robustLocus (matPoly P).
- stableCore f := ⋃ { S | IsOpenMap (restrictToTarget f S) } (Glaeser.lean), i.e. the largest set on which f restricted to the set, with codomain closure (range f), is an open map. This is the greatest Glaeser fixed point (stableCore_eq_gfp). It matches the mathematical notion.
- The proof is stableCore ⊆ openLocus, then openLocus = robustLocus (the earlier robustLocus_eq_openLocus_matPoly), then robustLocus ⊆ stableCore. It is valid and has no extra hypotheses.
- There are no hypotheses that could be vacuous. It holds for all n, including n = 0, and for both 𝕜 = ℝ and 𝕜 = ℂ.

### C. Updated flagship_presentation_minimality
Formal statement: for q : Q → HermitianMat 𝕜 n that is **continuous and surjective** (the earlier IsOpenMap q is **dropped**), R > 0, and tauBall P R 0 = P.tau, with f = matPoly P, f' = f ∘ q, K = closed ball of radius R in operator norm:
1. W_inf_target f' K = 0;
2. if robustLocus f' is nonempty: for all j ≥ 1, W_R f K j ≤ W_R f' K j, and j < C(n+τ−1, n) implies 0 < W_R f' K j;
3. if stableCore f' is nonempty: for all j ≥ 1, W_R f K j ≤ W_M f' K j, and j < C(n+τ−1, n) implies 0 < W_M f' K j.

Definitions checked: W_R f = W (fun c => f '' componentSet f c), the robust-component outputs, so W_R f = W (compOutputs P) as in flagship_main_theorem. W_M f = W (fun c => f '' stableComponentSet f c), the stable-core-component outputs. W_inf_target f K = sup over x in K of infDist x (closure (range f)).

Findings:
- **Hypotheses are weaker, so the theorem applies more widely.** Dropping openness of q is a genuine strengthening of the scope. The class of continuous surjective reparameterizations is inhabited (e.g. id, and the continuous surjective universalProj f).
- **The comparison and positivity clauses are not weakened.** They give W_R f ≤ W_R f' and W_R f ≤ W_M f', which the old statement did not state explicitly, and they keep the strict positivity below the threshold C(n+τ−1, n). For open surjective q, robustLocus f' = q ⁻¹' robustLocus f is nonempty, so clause 2 recovers the old positivity conclusion.
- **The Nonempty instance binders** on clauses 2 and 3 are needed for the statements to make sense. When the index type of components is empty there is no nonempty menu, so W is an infimum over the empty set. They do not hide a contradiction. Clause 3 covers presentations whose robust locus is empty but whose stable core is not.
- htau is satisfiable by exists_threshold_radius, as before. There is no n = 0 problem, because τ ≥ 1.

**Non-blocking observation (conjunct 1 is weak).** W_inf_target f' K = 0 follows from surjectivity of f' alone (range f' = range f = univ). It does not say that the closed outputs of the robust or stable components of f' are dense in K. The old statement's "W_inf (component outputs of f') K = 0" did say that, but only for open q. So conjunct 1 is true but carries little information, and the substantive content of the theorem is in clauses 2 and 3. This is a matter of strength of statement, not a false or vacuous claim, so it does not block.

### D. Addendum verdict
**PASS.** 0 blocking issues, 0 forbidden tokens, all kernel checks pass, 52/52 theorems depend only on the standard three axioms. The new identity stableCore = robustLocus for matPoly P is correct. The updated presentation-minimality theorem is correctly stated and broader in scope (no openness of q is required). Its only weakness is that conjunct 1, W_inf_target = 0, is automatic from surjectivity.
