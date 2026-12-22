# Independent Clean-Room Verification (Gate 2) & Mathematical/Lean Referee Report (Gate 3) — P3 (`StructureCompetition/MATRIX-POLYNOMIAL.md`)

- **Date**: 2026-12-22 (UTC+8)
- **Target Workspace**: `/workspace/monograph-lean437/` (read-only audit; no `.lean` files or `.lake/` modified)
- **Upstream Manuscript**: `origin/research/mf25-function-field-abc:StructureCompetition/MATRIX-POLYNOMIAL.md`
- **Clean-Room Directory**: `/tmp/cleanroom-matrixpoly/`
- **Toolchain / Mathlib**: `leanprover/lean4:v4.37.1`

---

## Executive Verdicts

- **Gate 2 (Non-Author Clean-Room Verification)**: **PASS**
- **Gate 3 (Independent Mathematical & Lean Referee)**: **FAIL** *(0 soundness errors in the Lean proofs; 2 blocking fidelity/honesty issues relative to `MATRIX-POLYNOMIAL.md` — both cleanly fixable)*

---

## Gate 2: Non-Author Clean-Room Verification — **PASS**

A fresh clean-room copy of `/workspace/monograph-lean437/` (excluding `.lake/`) was created at `/tmp/cleanroom-matrixpoly/` with `.lake/packages` symlinked read-only to `/workspace/monograph-lean437/.lake/packages`. All checks passed cleanly:

1. **Full Clean-Room Build**:
   - Command: `lake build StructureCompetition.MatrixPolynomial Audit.AxiomsMatrixPolynomial`
   - Result: **exit 0, 0 errors, 0 warnings**.
2. **Kernel Verification (`--trust=0`)**:
   - Command: `lake env lean --trust=0 <file>` on all 10 P3 files:
     1. `StructureCompetition/MatrixPolynomial.lean`
     2. `StructureCompetition/MatrixPolynomial/MultisetCounting.lean`
     3. `StructureCompetition/MatrixPolynomial/ScalarBranches.lean`
     4. `StructureCompetition/MatrixPolynomial/SharpDegreeBound.lean`
     5. `StructureCompetition/MatrixPolynomial/SpectralLocus.lean`
     6. `StructureCompetition/MatrixPolynomial/MatrixOpenLocus.lean`
     7. `StructureCompetition/MatrixPolynomial/MatrixComponents.lean`
     8. `StructureCompetition/MatrixPolynomial/OperatorNorm.lean`
     9. `StructureCompetition/MatrixPolynomial/Main.lean`
     10. `Audit/AxiomsMatrixPolynomial.lean`
   - Result: **10/10 files exit 0, 0 warnings** (0 stdout on the 9 source files; only `#print axioms` output on `AxiomsMatrixPolynomial.lean`).
3. **Forbidden-Token Regex Scan**:
   - Pattern: `\b(sorry|admit|axiom|unsafe|implemented_by|native_decide|partial|sorryAx|extern)\b|set_option.*false`
   - Result: **0 hits** across all 10 P3 `.lean` files.
4. **Axiom Audit**:
   - Command: `lake env lean Audit/AxiomsMatrixPolynomial.lean`
   - Result: **51/51** audited declarations depend **only** on subsets of `[propext, Classical.choice, Quot.sound]`. **0 disallowed axioms.**

---

## Gate 3: Independent Mathematical & Lean Referee — **FAIL**

### Summary of Mathematical Soundness
All 8 implementation modules (~7,590 lines of Lean 4) are **mathematically sound, non-vacuous, and genuinely prove their stated Lean theorems** from first principles. In particular, the hardest analytical and topological core of `MATRIX-POLYNOMIAL.md` is formalized at monograph quality:
- Uniform treatment of real symmetric (`𝕜 = ℝ`) and complex Hermitian (`𝕜 = ℂ`) matrices via `[RCLike 𝕜]`.
- Exact spectral characterization of Lemma 1 (including stationary points of inflection and excluding eigenvalue collisions via Lagrange interpolation).
- Explicit $2\times 2$ Givens-rotation path-connectedness of unitary/orthogonal orbits, component–word bijection, and exact closed-output formula Eq. (2).
- Exact global count $\binom{n+\tau-1}{n}$, threshold radius $R_0$, operator-norm and arbitrary-norm Eq. (1) phase transition, and explicit sharp odd-degree construction $p_\varepsilon$ attaining $\binom{n+(D-1)/2}{n}$ for every odd $D = 2r - 1$.
- Exact operator-norm ball and sphere error curves Eqs. (4)–(5), and the $n+1$ private unit Schatten $t$-norm targets for the cubic $u^3 - 3a^2 u$ when $2a^3 < n^{-1/t}$.

However, ruthless comparison against `MATRIX-POLYNOMIAL.md` and `Audit/STATUS_MATRIX_POLYNOMIAL.md` reveals **2 blocking issues** and **4 minor non-blocking items**.

---

### Blocking Issues

#### B1. Presentation Minimality Weakened to Open Surjections (`Main.lean:615`)
- **Manuscript (`MATRIX-POLYNOMIAL.md` intro & §2)**: Claims Eq. (1) is the least possible number across **all** continuous presentations retaining the computation $A$ in the sense of `STABLE-CORE.md` ("The first lemma and [the simultaneous minimum theorem](STABLE-CORE.md) transfer this obstruction to every continuous presentation").
- **Actual Lean code (`Main.lean:615–621`)**:
  ```lean
  theorem flagship_presentation_minimality (P : OddPosLeadPoly)
      {P' : Type*} [TopologicalSpace P'] {q : P' → HermitianMat 𝕜 n}
      (hq_cont : Continuous q) (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
      ...
  ```
  Because `Main.lean` imports P0's `StructureCompetition.Presentation` (`theorem2_errors`) rather than P1's `StructureCompetition.StableCore` (which was developed in parallel in another workspace), `flagship_presentation_minimality` requires the **strictly stronger hypothesis `hq_open : IsOpenMap q`**.
- **Why this is blocking**: Dropping `IsOpenMap q` is the entire point of citing `STABLE-CORE.md` in `MATRIX-POLYNOMIAL.md` §2. Non-open continuous surjections (such as folded or pinched reparametrizations) are excluded by the current theorem statement.
- **Required fix**: Either (a) integrate P1's `StructureCompetition.StableCore` (Theorem 1, which removes `hq_open` and proves simultaneous minimality over all continuous surjections `q : P' → HermitianMat 𝕜 n`) once P3 is combined with P1 on `formalization/structure-competition-lean`, or (b) if P3 must remain standalone without P1, explicitly downgrade `§2 Minimality` in `STATUS_MATRIX_POLYNOMIAL.md` from `完全证明` to `条件完成` with the `IsOpenMap q` caveat clearly documented.

#### B2. Inaccuracies & Overclaims in `Audit/STATUS_MATRIX_POLYNOMIAL.md`
Three entries in `Audit/STATUS_MATRIX_POLYNOMIAL.md` do not accurately reflect either the Lean code or `MATRIX-POLYNOMIAL.md`:
1. **Row 3 (§1 Lemma 1) states a mathematically FALSE characterization**:
   - Status ledger claims: `openLocus (matPoly P) = robustLocus (matPoly P) = {A : ∀ i, P'(λ_i(A)) ≠ 0}`.
   - This formula is **false on two counts**: (i) it omits the collision condition ($\lambda_i \neq \lambda_j \implies p(\lambda_i) \neq p(\lambda_j)$), and (ii) it falsely excludes stationary points of inflection where $p'(\lambda_i) = 0$ (which `MATRIX-POLYNOMIAL.md` explicitly emphasizes *are* in the open locus!).
   - Note: The actual Lean code in `MatrixOpenLocus.lean:264–267` (`IsSpectralOpen`) is **100% correct** (`¬ IsLocalExtr P.p.eval (sortedEig A i)` and `sortedEig A i ≠ sortedEig A j → P.p.eval (sortedEig A i) ≠ P.p.eval (sortedEig A j)`). Only the status ledger is wrong, but an audit ledger claiming a false theorem must be corrected.
2. **Row 11 (§2 Minimality)** is marked `完全证明` without flagging that `hq_open : IsOpenMap q` is an extra hypothesis relative to `MATRIX-POLYNOMIAL.md` §2.
3. **Row 16 (§5 Block Composition)** is marked `完全证明` citing `card_block_monoWords` (`MultisetCounting.lean:992`), which proves only the pure combinatorial product identity `Nat.card (∀ b, MonoWord (n b) (τ b)) = ∏ b, Nat.choose (n b + τ b - 1) (n b)`. The actual analytical block-diagonal composition theorem of §5 (product of open/robust loci, ball error curve product, and sphere error curve subtracting the interior-letter product for block-diagonal matrix polynomials under the max operator norm) is **not formalized**. Likewise, **§3 coefficient-space stability** (persistence on a Euclidean open set of polynomial coefficients with uniform positive lower bound) is **not formalized** and is omitted from the ledger.
- **Required fix**: Update `STATUS_MATRIX_POLYNOMIAL.md` so that Row 3 states the true `IsSpectralOpen` characterization, Row 11 and Row 16 are honestly labeled `条件完成` (with exact scope noted) unless completed, and §3 coefficient-space stability is explicitly recorded as omitted / out-of-scope or formalized.

---

### Detailed Audit by Section

#### 1. Definitional Fidelity
- `OddPosLeadPoly` (`ScalarBranches.lean:36`): exact match (`p : ℝ[X]`, `Odd p.natDegree`, `0 < p.leadingCoeff`).
- `extrFinset`, `openInterval`, `closedRange`, `tau` (`ScalarBranches.lean`): `IsLocalExtr P.p.eval c` coincides with strict local extremum for nonconstant polynomials, so stationary points of inflection are properly excluded from `extrFinset` and not cut. `tau P = minCoverCount P.closedRange Set.univ` matches $\tau$.
- `HermitianMat 𝕜 n` (`SpectralLocus.lean:35`): `{ A : Matrix (Fin n) (Fin n) 𝕜 // A.IsHermitian }` over `[RCLike 𝕜]` unifies real symmetric and complex Hermitian matrices with the L2 operator norm.
- `sortedEig`, `matPoly`, `schattenNorm`, `hermitianSubmodule`, `withHermitianNorm`: all exact matches; `hermitianSubmodule` cleanly avoids any `MetricSpace` instance diamond on `HermitianMat 𝕜 n`.

#### 2. §1 Lemmas 1 & 2 (`MatrixOpenLocus.lean`, `MatrixComponents.lean`)
- **Lemma 1**: `isOpen_isSpectralOpen`, `isSpectralOpen_subset_robustLocus`, `openLocus_matPoly_eq`, `robustLocus_matPoly_eq`, and `robustLocus_eq_openLocus_matPoly` are completely rigorous. The collision obstruction (`no_collision_of_mem_openLocus`) constructs an explicit Hermitian perturbation $B$ non-commuting with $A$ on a colliding eigenspace and uses Lagrange interpolation on the spectrum of $Y + t B$ to force every preimage $A'$ to commute with $B$ — a clean, completely faithful proof.
- **Lemma 2**: `exists_joined_diagonal_unitary` reduces any unitary/orthogonal matrix to a diagonal unitary via explicit $2\times 2$ Givens rotations (uniformly over `RCLike 𝕜`, avoiding the $\det = -1$ obstruction in the real case because diagonal $\pm 1$ matrices fix diagonal Hermitian matrices under conjugation!). `isPathConnected_wordFiber`, `componentWord_bijective`, `finite_connectedComponents_matPoly`, and `closedOutput_component_eq` (Eq. (2)) are all completely verified.

#### 3. §2 Flagship Main Theorem Eq. (1) & §3 Sharp Degree Bound (`Main.lean`, `SharpDegreeBound.lean`)
- `exists_threshold_radius`, `exact_global_strategy_count`, `flagship_main_theorem`, `flagship_main_theorem_any_norm`: all hold for every `n : ℕ` (including `n = 0`, where `Nat.choose (0 + τ - 1) 0 = 1`, `1 ≤ j < 1` is vacuous, and `W_j = 0` for `j ≥ 1`).
- `exists_sharp_odd_poly`, `sharp_strategyCount_degree_bound`, `flagship_degree_bound`, `flagship_sharp_degree_bound`: explicitly formalizes $p_\varepsilon(x) = \int_0^x \prod_{i=1}^{r-1} ((t-i)^2 - \varepsilon^2)\,dt$ and proves `P.tau = r` for sufficiently small $\varepsilon > 0$ (and `r = 1` with empty product), attaining equality for every odd degree $D = 2r - 1$.
- Presentation minimality: see **Blocking Issue B1** above.

#### 4. §4 & §5 (`OperatorNorm.lean`)
- **§4 Cubic family**: `cubicPoly_zero_tau` ($\tau = 1$ at $a = 0$), `cubicPoly_pos_tau` ($\tau = 2$ for $a > 0$), and `cubic_private_schatten_targets` ($n + 1$ targets $Y_k = \operatorname{diag}(-r, \dots, -r, r, \dots, r)$ with $r = n^{-1/t}$ on the unit Schatten $t$-norm sphere for $2a^3 < n^{-1/t}$, $t \ge 1$, $n \ge 1$, each in a closed component output and no component containing two).
- **§5 Eq. (4) & Eq. (5)**: `W_le_iff_ball` (exact iff on `Metric.closedBall 0 R` for all `n : ℕ`, `R > 0`, `δ ≥ 0`, `j ≥ 1`), `W_le_sphere_of_tau_eq_one`, and `W_le_iff_sphere_of_two_le` (exact iff on `Metric.sphere 0 R` for `n ≥ 1`, `R > 0`, `δ ≥ 0`, `τ_ball ≥ 2`, `j ≥ 1`). Proofs via greedy separation witnesses, Weyl's inequality, and monotone endpoint clipping are faithful and complete.

---

### Minor Non-Blocking Polish Items

1. **`flagship_main_theorem_any_norm` test set (`Main.lean:506`)**: The compact test set `KN` is `withHermitianNorm N '' Metric.closedBall 0 R` (the operator-norm ball measured in norm `N`), rather than directly `Metric.closedBall (0 : WithNorm N) R'`. By norm equivalence, any sufficiently large `N`-ball contains `KN` (so `W_j > 0` for `1 ≤ j < K(n, τ)` and `W_∞ = 0` immediately transfer to any sufficiently large `N`-ball), and stating a direct `N`-ball corollary would make the arbitrary-norm statement even more self-contained.
2. **§4 Schatten unit-sphere `W_j > 0` corollary (`OperatorNorm.lean:915`)**: `cubic_private_schatten_targets` proves the $n+1$ private unit-sphere targets, which directly implies `W_j > 0` for `1 ≤ j ≤ n` on the unit Schatten $t$-norm sphere; adding that 10-line corollary would directly mirror the prose of §4 ("on the unit sphere itself, precisely $n+1$ strategies are necessary").
3. **§3 Coefficient-space stability**: Not yet formalized; could be added as an optional follow-up lemma using continuity of simple roots of $p'$ and ordered eigenvalues.
4. **§5 Analytical block-diagonal composition**: Currently only the combinatorial product `card_block_monoWords` is formalized; lifting it to a product map `(i : B) → HermitianMat 𝕜 (n i)` with the `Pi` (max) operator norm would complete the analytical §5 block-composition paragraph.

---

## Re-verification Addendum (2026-12-22 12:11 UTC+8) — after fixes for B1 and B2

### Updated verdicts
- **Gate 2: PASS**
- **Gate 3: PASS** (B1 and B2 resolved; 0 blocking issues; 2 new minor non-blocking remarks below)

### Gate 2 delta (clean room `/tmp/cleanroom-matrixpoly-v2/`, copy excluding `.lake`, `.lake/packages` symlinked read-only)
- `lake build StructureCompetition.MatrixPolynomial Audit.AxiomsMatrixPolynomial`: exit 0, 0 errors, 0 warnings.
- `lake env lean --trust=0`: `Main.lean`, `MatrixPolynomial.lean`, `Audit/AxiomsMatrixPolynomial.lean` all exit 0, 0 warnings. (Additionally re-ran all 10 P3 files: 10/10 exit 0, 0 warnings.)
- Forbidden-token scan on P3 files plus the synced `StructureCompetition/StableCore.lean` and `StructureCompetition/StableCore/*.lean`: 0 hits.
- `#print axioms`: **52/52** declarations (51 previous + new `stableCore_matPoly_eq_robustLocus`) depend only on `[propext, Classical.choice, Quot.sound]`.

### B1 — presentation minimality: RESOLVED
- `Main.lean` now imports `StructureCompetition.StableCore`.
- `stableCore_matPoly_eq_robustLocus` (`Main.lean:615`): `stableCore (matPoly P) = robustLocus (matPoly P)`, from `stableCore ⊆ openLocus`, Lemma 1 (`robustLocus = openLocus`), and `robustLocus ⊆ stableCore`. Correct.
- `flagship_presentation_minimality` (`Main.lean:627`): hypotheses are only `Continuous q` and `Function.Surjective q` for `q : Q → HermitianMat 𝕜 n`; **no `IsOpenMap q`**. Conclusions for `f' = matPoly P ∘ q`: `W_inf_target f' K = 0` (unconditional); `W_R f K j ≤ W_R f' K j` and `W_R f K j ≤ W_M f' K j`, with `0 <` for `1 ≤ j < K(n, τ)`. The proof uses P1 lemmas `W_M_le_W_R_comp`, `W_M_le_W_M_comp`, `W_M_eq_W_R_of_stableCore_eq_robustLocus`, none of which assume openness of `q`. This matches "across all continuous presentations" in `MATRIX-POLYNOMIAL.md`.

### B2 — status ledger: RESOLVED
- §1 Lemma 1 row now states `IsSpectralOpen P`: no strict local extremum among the eigenvalues, and no collisions `λ_i ≠ λ_j → P(λ_i) ≠ P(λ_j)`. This matches `MatrixOpenLocus.lean:266–267`. The false `P' ≠ 0` wording is gone.
- §2 Minimality row describes the unconditional (no `IsOpenMap`) statement and is genuinely `完全证明`.
- §5 Block Composition is split: combinatorics (`card_block_monoWords`) `完全证明`; analytical block-diagonal product map `未形式化（后续扩展）`.
- §3 Coefficient-space stability is listed as `未形式化（后续扩展）`.

### New minor non-blocking remarks
1. **Instance side conditions**: the `W_R`/`W_M` conclusions of `flagship_presentation_minimality` are stated under `[Nonempty (ConnectedComponents (robustLocus f'))]` / `[Nonempty (ConnectedComponents (stableCore f'))]`. If the lifted locus is empty there is no nonempty menu, so under the `sInf ∅ = 0` convention the positivity claim is not literally expressible there. Mathematically a presentation with no strategies is no better, so this is a formulation caveat, not a gap. Optionally add a clause covering the empty case.
2. **Norm scope of minimality**: `flagship_presentation_minimality` is stated in the operator norm on `HermitianMat 𝕜 n`. The manuscript says "for any norm". Optionally transfer it to arbitrary norms using the existing bilipschitz comparison `W_withNorm_bounds`.
