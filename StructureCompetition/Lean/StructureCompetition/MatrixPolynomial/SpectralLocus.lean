module

public import StructureCompetition.OpenLocus
public import StructureCompetition.Components
public import StructureCompetition.MatrixPolynomial.ScalarBranches
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hermitian Matrix Space, Sorted Eigenvalues, Weyl's Inequality, and Matrix Polynomials

Formalizes the spectral analysis foundations for `StructureCompetition/MATRIX-POLYNOMIAL.md`:
- `HermitianMat 𝕜 n`: `n × n` Hermitian (or real symmetric when `𝕜 = ℝ`) matrices over
  `[RCLike 𝕜]`, equipped with the L2 operator norm.
- `sortedEig A : Fin n → ℝ` (`λ_0 ≤ ... ≤ λ_{n-1}`) and `sortedBasis A`, `sortedUnitary A`.
- Unitary invariance and exact operator norm formula `‖A‖_op = max_i |sortedEig A i|`.
- **Weyl's inequality**: `|sortedEig A i - sortedEig B i| ≤ ‖A - B‖_op`, giving
  1-Lipschitzness and continuity of `sortedEig`.
- The matrix polynomial map `matPoly P A = p(A)`, its spectral action, continuity,
  and surjectivity.
-/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

open Matrix Polynomial Set Filter Topology Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The space of `n × n` Hermitian (or real symmetric when `𝕜 = ℝ`) matrices over `𝕜`,
equipped with the subtype topology and L2 operator norm metric. -/
abbrev HermitianMat (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :=
  { A : Matrix (Fin n) (Fin n) 𝕜 // A.IsHermitian }

namespace HermitianMat

/-- Real diagonal Hermitian matrix from `d : Fin n → ℝ`. -/
noncomputable def diag (d : Fin n → ℝ) : HermitianMat 𝕜 n :=
  ⟨Matrix.diagonal (fun i => (d i : 𝕜)), by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]⟩

/-- Unitary conjugation of a Hermitian matrix. -/
noncomputable def conj (U : Matrix.unitaryGroup (Fin n) 𝕜) (A : HermitianMat 𝕜 n) :
    HermitianMat 𝕜 n :=
  ⟨U.1 * A.1 * U.1ᴴ, by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, A.2.eq, Matrix.mul_assoc]⟩

/-- Equivalence sending `Fin (Fintype.card (Fin n))` to `Fin n` in increasing-eigenvalue order. -/
def sortedEquiv (n : ℕ) : Fin (Fintype.card (Fin n)) ≃ Fin n :=
  (finCongr (Fintype.card_fin n)).trans Fin.revPerm

/-- Sorted eigenvalues `λ_0 ≤ λ_1 ≤ ... ≤ λ_{n-1}` of a Hermitian matrix. -/
noncomputable def sortedEig (A : HermitianMat 𝕜 n) (i : Fin n) : ℝ :=
  A.2.eigenvalues₀ ((sortedEquiv n).symm i)

lemma sortedEig_monotone (A : HermitianMat 𝕜 n) : Monotone (sortedEig A) := by
  intro i j hij
  unfold sortedEig
  apply A.2.eigenvalues₀_antitone
  have hrev : Fin.rev j ≤ Fin.rev i := Fin.rev_le_rev.mpr hij
  exact Fin.mk_le_mk.mpr hrev

/-- Orthonormal eigenbasis of `A` ordered by `sortedEig A`. -/
noncomputable def sortedBasis (A : HermitianMat 𝕜 n) :
    OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
  ((isSymmetric_toEuclideanLin_iff.mpr A.2).eigenvectorBasis finrank_euclideanSpace).reindex
    (sortedEquiv n)

lemma toEuclideanLin_sortedBasis (A : HermitianMat 𝕜 n) (i : Fin n) :
    A.1.toEuclideanLin (sortedBasis A i) = (sortedEig A i : 𝕜) • sortedBasis A i := by
  unfold sortedBasis sortedEig
  rw [OrthonormalBasis.reindex_apply]
  have h := (isSymmetric_toEuclideanLin_iff.mpr A.2).apply_eigenvectorBasis
    finrank_euclideanSpace ((sortedEquiv n).symm i)
  exact h

/-- Unitary matrix whose columns are `sortedBasis A`. -/
noncomputable def sortedUnitary (A : HermitianMat 𝕜 n) : Matrix.unitaryGroup (Fin n) 𝕜 :=
  ⟨(EuclideanSpace.basisFun (Fin n) 𝕜).toBasis.toMatrix (sortedBasis A).toBasis,
    (EuclideanSpace.basisFun (Fin n) 𝕜).toMatrix_orthonormalBasis_mem_unitary (sortedBasis A)⟩

lemma spectral_eq_conj_sortedDiag (A : HermitianMat 𝕜 n) :
    A = (diag (sortedEig A)).conj (sortedUnitary A) := by
  apply Subtype.ext
  change A.1 = (sortedUnitary A).1 * Matrix.diagonal (fun i => (sortedEig A i : 𝕜)) * (sortedUnitary A).1ᴴ
  -- Verify equality on EuclideanSpace basis via toEuclideanLin!
  have hlin : A.1.toEuclideanLin =
      ((sortedUnitary A).1 * Matrix.diagonal (fun i => (sortedEig A i : 𝕜)) * (sortedUnitary A).1ᴴ).toEuclideanLin := by
    apply (sortedBasis A).toBasis.ext
    intro i
    change A.1.toEuclideanLin (sortedBasis A i) = _
    rw [toEuclideanLin_sortedBasis]
    -- Compute RHS applied to sortedBasis A i:
    -- Uᴴ * (sortedBasis A i) = e_i, diag * e_i = λ_i e_i, U * e_i = sortedBasis A i!
    have hU : ∀ j : Fin n, (sortedUnitary A).1.toEuclideanLin (EuclideanSpace.basisFun (Fin n) 𝕜 j) =
        sortedBasis A j := by
      intro j
      ext k
      simp only [sortedUnitary, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.basisFun_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
        PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Module.Basis.toMatrix_apply]
      simp
    have hUstar : (sortedUnitary A).1ᴴ.toEuclideanLin (sortedBasis A i) =
        EuclideanSpace.basisFun (Fin n) 𝕜 i := by
      have hmul : (sortedUnitary A).1ᴴ * (sortedUnitary A).1 = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp (sortedUnitary A).2
      rw [← hU i]
      calc (sortedUnitary A).1ᴴ.toEuclideanLin
            ((sortedUnitary A).1.toEuclideanLin (EuclideanSpace.basisFun (Fin n) 𝕜 i))
          = ((sortedUnitary A).1ᴴ * (sortedUnitary A).1).toEuclideanLin
              (EuclideanSpace.basisFun (Fin n) 𝕜 i) := by
            ext j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        _ = (1 : Matrix (Fin n) (Fin n) 𝕜).toEuclideanLin (EuclideanSpace.basisFun (Fin n) 𝕜 i) := by
            rw [hmul]
        _ = EuclideanSpace.basisFun (Fin n) 𝕜 i := by simp
    have hdiag : (Matrix.diagonal (fun j => (sortedEig A j : 𝕜))).toEuclideanLin
        (EuclideanSpace.basisFun (Fin n) 𝕜 i) =
        (sortedEig A i : 𝕜) • EuclideanSpace.basisFun (Fin n) 𝕜 i := by
      ext j
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply,
        Matrix.mulVec_diagonal, EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    symm
    change ((sortedUnitary A).1 * Matrix.diagonal (fun j => (sortedEig A j : 𝕜)) * (sortedUnitary A).1ᴴ).toEuclideanLin
          (sortedBasis A i) = (sortedEig A i : 𝕜) • sortedBasis A i
    calc ((sortedUnitary A).1 * Matrix.diagonal (fun j => (sortedEig A j : 𝕜)) * (sortedUnitary A).1ᴴ).toEuclideanLin
          (sortedBasis A i)
        = (sortedUnitary A).1.toEuclideanLin
            ((Matrix.diagonal (fun j => (sortedEig A j : 𝕜))).toEuclideanLin
              ((sortedUnitary A).1ᴴ.toEuclideanLin (sortedBasis A i))) := by
          ext j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      _ = (sortedUnitary A).1.toEuclideanLin
            ((sortedEig A i : 𝕜) • EuclideanSpace.basisFun (Fin n) 𝕜 i) := by
          rw [hUstar, hdiag]
      _ = (sortedEig A i : 𝕜) • sortedBasis A i := by
          rw [map_smul, hU i]
  exact Matrix.toEuclideanLin.injective hlin

/-- Rayleigh quotient expansion in `sortedBasis A`:
`re ⟪x, A x⟫ = ∑ k, sortedEig A k * ‖⟪sortedBasis A k, x⟫‖ ^ 2`. -/
lemma re_inner_eq_sum_sortedEig (A : HermitianMat 𝕜 n) (x : EuclideanSpace 𝕜 (Fin n)) :
    RCLike.re ⟪x, A.1.toEuclideanLin x⟫_𝕜 =
      ∑ k : Fin n, sortedEig A k * ‖⟪sortedBasis A k, x⟫_𝕜‖ ^ 2 := by
  let b := sortedBasis A
  have hx : x = ∑ k : Fin n, ⟪b k, x⟫_𝕜 • b k := (b.sum_repr' x).symm
  have hAx : A.1.toEuclideanLin x = ∑ k : Fin n, ((sortedEig A k : 𝕜) * ⟪b k, x⟫_𝕜) • b k := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, toEuclideanLin_sortedBasis, smul_smul, mul_comm]
  have hinner : ⟪x, A.1.toEuclideanLin x⟫_𝕜 =
      ∑ k : Fin n, (sortedEig A k : 𝕜) * (star ⟪b k, x⟫_𝕜 * ⟪b k, x⟫_𝕜) := by
    rw [hAx, show ⟪x, ∑ k : Fin n, ((sortedEig A k : 𝕜) * ⟪b k, x⟫_𝕜) • b k⟫_𝕜 =
      ⟪∑ k : Fin n, ⟪b k, x⟫_𝕜 • b k, ∑ k : Fin n, ((sortedEig A k : 𝕜) * ⟪b k, x⟫_𝕜) • b k⟫_𝕜 from
      congrArg (fun u => ⟪u, _⟫_𝕜) hx]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal k k), ite_eq_left rfl, mul_one]
      change star ⟪b k, x⟫_𝕜 * ((sortedEig A k : 𝕜) * ⟪b k, x⟫_𝕜) = _
      ring
    · intro j _ hjk
      rw [inner_smul_left, inner_smul_right, b.orthonormal.2 (Ne.symm hjk), mul_zero, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hinner, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hnorm : star ⟪b k, x⟫_𝕜 * ⟪b k, x⟫_𝕜 = ((‖⟪b k, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    change (starRingEnd 𝕜) ⟪b k, x⟫_𝕜 * ⟪b k, x⟫_𝕜 = _
    rw [RCLike.conj_mul, RCLike.ofReal_pow]
  rw [hnorm, ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- **Weyl's Inequality** (Courant-Fischer subspace intersection proof):
`|sortedEig A i - sortedEig B i| ≤ ‖A.1 - B.1‖` for all Hermitian `A, B` and `i : Fin n`. -/
theorem weyl_ineq (A B : HermitianMat 𝕜 n) (i : Fin n) :
    |sortedEig A i - sortedEig B i| ≤ ‖A.1 - B.1‖ := by
  -- Prove one-sided bound: sortedEig A i - sortedEig B i ≤ ‖A.1 - B.1‖, then swap!
  have hone : ∀ (X Y : HermitianMat 𝕜 n), sortedEig X i - sortedEig Y i ≤ ‖X.1 - Y.1‖ := by
    intro X Y
    let E := EuclideanSpace 𝕜 (Fin n)
    let bX := sortedBasis X
    let bY := sortedBasis Y
    let V : Submodule 𝕜 E := Submodule.span 𝕜 (bY '' { k : Fin n | k ≤ i })
    let W : Submodule 𝕜 E := Submodule.span 𝕜 (bX '' { k : Fin n | i ≤ k })
    -- Compute finrank V = i + 1 and finrank W = n - i
    have hV_dim : Module.finrank 𝕜 V = i.1 + 1 := by
      have hli : LinearIndependent 𝕜 (fun k : { k : Fin n // k ≤ i } => bY k.1) :=
        bY.toBasis.linearIndependent.comp _ Subtype.val_injective
      have hspan : V = Submodule.span 𝕜 (Set.range fun k : { k : Fin n // k ≤ i } => bY k.1) := by
        dsimp only [V]; congr 1; ext v; simp
      rw [hspan, finrank_span_eq_card hli]
      have hcard : Fintype.card { k : Fin n // k ≤ i } = (Finset.Iic i).card := by
        rw [Fintype.card_subtype]; congr 1; ext k; simp
      rw [hcard, Fin.card_Iic]
    have hW_dim : Module.finrank 𝕜 W = n - i.1 := by
      have hli : LinearIndependent 𝕜 (fun k : { k : Fin n // i ≤ k } => bX k.1) :=
        bX.toBasis.linearIndependent.comp _ Subtype.val_injective
      have hspan : W = Submodule.span 𝕜 (Set.range fun k : { k : Fin n // i ≤ k } => bX k.1) := by
        dsimp only [W]; congr 1; ext v; simp
      rw [hspan, finrank_span_eq_card hli]
      have hcard : Fintype.card { k : Fin n // i ≤ k } = (Finset.Ici i).card := by
        rw [Fintype.card_subtype]; congr 1; ext k; simp
      rw [hcard, Fin.card_Ici]
    have hE_dim : Module.finrank 𝕜 E = n := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    have hinf_pos : 0 < Module.finrank 𝕜 (V ⊓ W : Submodule 𝕜 E) := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
      have hsup : Module.finrank 𝕜 (V ⊔ W : Submodule 𝕜 E) ≤ Module.finrank 𝕜 E :=
        Submodule.finrank_le _
      have hi := i.2
      omega
    -- Pick a nonzero vector in V ⊓ W and normalize it to unit norm!
    have hne_bot : (V ⊓ W : Submodule 𝕜 E) ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hinf_pos; omega
    obtain ⟨v0, hv0_mem, hv0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hv0_norm : ‖v0‖ ≠ 0 := norm_ne_zero_iff.mpr hv0_ne
    let x : E := ((‖v0‖⁻¹ : ℝ) : 𝕜) • v0
    have hx_norm : ‖x‖ = 1 := by
      simp only [x, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv0_ne))]
      exact inv_mul_cancel₀ hv0_norm
    have hxV : x ∈ V := V.smul_mem _ hv0_mem.1
    have hxW : x ∈ W := W.smul_mem _ hv0_mem.2
    -- Since x ∈ V = span {bY k | k ≤ i}, for all k > i we have ⟪bY k, x⟫ = 0!
    have hxV_orth : ∀ k : Fin n, i < k → ⟪bY k, x⟫_𝕜 = 0 := by
      intro k hk
      refine Submodule.span_induction (p := fun u _ => ⟪bY k, u⟫_𝕜 = 0) ?_ ?_ ?_ ?_ hxV
      · rintro _ ⟨j, hj, rfl⟩
        exact bY.orthonormal.2 (ne_of_gt (lt_of_le_of_lt hj hk))
      · simp
      · intro u1 u2 _ _ h1 h2; rw [inner_add_right, h1, h2, add_zero]
      · intro c u _ hu; rw [inner_smul_right, hu, mul_zero]
    -- Since x ∈ W = span {bX k | i ≤ k}, for all k < i we have ⟪bX k, x⟫ = 0!
    have hxW_orth : ∀ k : Fin n, k < i → ⟪bX k, x⟫_𝕜 = 0 := by
      intro k hk
      refine Submodule.span_induction (p := fun u _ => ⟪bX k, u⟫_𝕜 = 0) ?_ ?_ ?_ ?_ hxW
      · rintro _ ⟨j, hj, rfl⟩
        exact bX.orthonormal.2 (ne_of_lt (lt_of_lt_of_le hk hj))
      · simp
      · intro u1 u2 _ _ h1 h2; rw [inner_add_right, h1, h2, add_zero]
      · intro c u _ hu; rw [inner_smul_right, hu, mul_zero]
    -- Parseval: ∑ k, ‖⟪bY k, x⟫‖^2 = ‖x‖^2 = 1 and ∑ k, ‖⟪bX k, x⟫‖^2 = ‖x‖^2 = 1
    have hparsevalY : ∑ k : Fin n, ‖⟪bY k, x⟫_𝕜‖ ^ 2 = 1 := by
      have h := bY.sum_sq_norm_inner_right x
      rw [hx_norm, one_pow] at h
      exact h
    have hparsevalX : ∑ k : Fin n, ‖⟪bX k, x⟫_𝕜‖ ^ 2 = 1 := by
      have h := bX.sum_sq_norm_inner_right x
      rw [hx_norm, one_pow] at h
      exact h
    -- Bound 1: re ⟪x, Y x⟫ ≤ sortedEig Y i
    have hY_le : RCLike.re ⟪x, Y.1.toEuclideanLin x⟫_𝕜 ≤ sortedEig Y i := by
      rw [re_inner_eq_sum_sortedEig]
      calc ∑ k : Fin n, sortedEig Y k * ‖⟪bY k, x⟫_𝕜‖ ^ 2
          ≤ ∑ k : Fin n, sortedEig Y i * ‖⟪bY k, x⟫_𝕜‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases hki : k ≤ i
            · exact mul_le_mul_of_nonneg_right (sortedEig_monotone Y hki) (sq_nonneg _)
            · push Not at hki
              rw [hxV_orth k hki, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]
        _ = sortedEig Y i * ∑ k : Fin n, ‖⟪bY k, x⟫_𝕜‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = sortedEig Y i := by rw [hparsevalY, mul_one]
    -- Bound 2: sortedEig X i ≤ re ⟪x, X x⟫
    have hX_ge : sortedEig X i ≤ RCLike.re ⟪x, X.1.toEuclideanLin x⟫_𝕜 := by
      rw [re_inner_eq_sum_sortedEig]
      calc sortedEig X i
          = sortedEig X i * ∑ k : Fin n, ‖⟪bX k, x⟫_𝕜‖ ^ 2 := by rw [hparsevalX, mul_one]
        _ = ∑ k : Fin n, sortedEig X i * ‖⟪bX k, x⟫_𝕜‖ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ k : Fin n, sortedEig X k * ‖⟪bX k, x⟫_𝕜‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases hik : i ≤ k
            · exact mul_le_mul_of_nonneg_right (sortedEig_monotone X hik) (sq_nonneg _)
            · push Not at hik
              rw [hxW_orth k hik, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]
    -- Combine with Cauchy-Schwarz and operator norm!
    have hdiff : sortedEig X i - sortedEig Y i ≤ RCLike.re ⟪x, (X.1 - Y.1).toEuclideanLin x⟫_𝕜 := by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub]
      linarith
    have hcs : RCLike.re ⟪x, (X.1 - Y.1).toEuclideanLin x⟫_𝕜 ≤ ‖X.1 - Y.1‖ := by
      calc RCLike.re ⟪x, (X.1 - Y.1).toEuclideanLin x⟫_𝕜
          ≤ ‖⟪x, (X.1 - Y.1).toEuclideanLin x⟫_𝕜‖ := RCLike.re_le_norm _
        _ ≤ ‖x‖ * ‖(X.1 - Y.1).toEuclideanLin x‖ := norm_inner_le_norm _ _
        _ = ‖(X.1 - Y.1).toEuclideanLin x‖ := by rw [hx_norm, one_mul]
        _ ≤ ‖(X.1 - Y.1).toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ :=
            (X.1 - Y.1).toEuclideanLin.toContinuousLinearMap.le_opNorm x
        _ = ‖X.1 - Y.1‖ := by rw [hx_norm, mul_one]; rfl
    exact hdiff.trans hcs
  rw [abs_le]
  constructor
  · have h := hone B A
    rw [norm_sub_rev B.1 A.1] at h
    linarith
  · exact hone A B

lemma lipschitzWith_sortedEig (i : Fin n) :
    LipschitzWith 1 (fun A : HermitianMat 𝕜 n => sortedEig A i) := by
  intro A B
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
  exact ENNReal.ofReal_le_ofReal (by
    rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
    exact weyl_ineq A B i)

lemma continuous_sortedEig (i : Fin n) :
    Continuous (fun A : HermitianMat 𝕜 n => sortedEig A i) :=
  (lipschitzWith_sortedEig i).continuous

/-- Operator norm bound by eigenvalues: `‖A.1‖ ≤ r` iff `∀ i, |sortedEig A i| ≤ r` (for `r ≥ 0`). -/
lemma opNorm_le_iff (A : HermitianMat 𝕜 n) {r : ℝ} (hr : 0 ≤ r) :
    ‖A.1‖ ≤ r ↔ ∀ i : Fin n, |sortedEig A i| ≤ r := by
  constructor
  · intro hA i
    let Z : HermitianMat 𝕜 n := ⟨0, Matrix.isHermitian_zero⟩
    have h0 : sortedEig Z i = 0 := by
      have hvec := toEuclideanLin_sortedBasis Z i
      simp only [Z, map_zero, LinearMap.zero_apply] at hvec
      have hne : sortedBasis Z i ≠ 0 := (sortedBasis Z).orthonormal.ne_zero i
      have hcoef : (sortedEig Z i : 𝕜) = 0 := (smul_eq_zero.mp hvec.symm).resolve_right hne
      exact RCLike.ofReal_eq_zero.mp hcoef
    have hw := weyl_ineq A Z i
    rw [h0, sub_zero, sub_zero] at hw
    exact hw.trans hA
  · intro hall
    -- Bound ‖A x‖ ≤ r ‖x‖ for all x ∈ EuclideanSpace 𝕜 (Fin n) using sortedBasis A!
    change ‖A.1.toEuclideanLin.toContinuousLinearMap‖ ≤ r
    refine ContinuousLinearMap.opNorm_le_bound _ hr fun x => ?_
    let b := sortedBasis A
    have hAx : A.1.toEuclideanLin x = ∑ k : Fin n, ((sortedEig A k : 𝕜) * ⟪b k, x⟫_𝕜) • b k := by
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, toEuclideanLin_sortedBasis, smul_smul, mul_comm]
    have hsq : ‖A.1.toEuclideanLin x‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
      rw [hAx, ← b.sum_sq_norm_inner_right]
      have hterm : ∀ k : Fin n, ‖⟪b k, ∑ j : Fin n, ((sortedEig A j : 𝕜) * ⟪b j, x⟫_𝕜) • b j⟫_𝕜‖ ^ 2 =
          |sortedEig A k| ^ 2 * ‖⟪b k, x⟫_𝕜‖ ^ 2 := by
        intro k
        rw [inner_sum, Finset.sum_eq_single k]
        · rw [inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal k k), ite_eq_left rfl, mul_one, norm_mul, RCLike.norm_ofReal, mul_pow]
        · intro j _ hjk
          rw [inner_smul_right, b.orthonormal.2 (Ne.symm hjk), mul_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      simp_rw [hterm]
      calc ∑ k : Fin n, |sortedEig A k| ^ 2 * ‖⟪b k, x⟫_𝕜‖ ^ 2
          ≤ ∑ k : Fin n, r ^ 2 * ‖⟪b k, x⟫_𝕜‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (hall k) 2) (sq_nonneg _)
        _ = r ^ 2 * ∑ k : Fin n, ‖⟪b k, x⟫_𝕜‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = r ^ 2 * ‖x‖ ^ 2 := by rw [b.sum_sq_norm_inner_right]
        _ = (r * ‖x‖) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg hr (norm_nonneg x))

/-- Unitary invariance of operator norm. -/
lemma opNorm_conj (U : Matrix.unitaryGroup (Fin n) 𝕜) (A : HermitianMat 𝕜 n) :
    ‖(A.conj U).1‖ = ‖A.1‖ := by
  -- Use L2 norm on EuclideanSpace: U is an isometry!
  have hU_iso : ∀ x : EuclideanSpace 𝕜 (Fin n), ‖U.1.toEuclideanLin x‖ = ‖x‖ := by
    intro x
    have hmul : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have hsq : ‖U.1.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : (‖U.1.toEuclideanLin x‖ ^ 2 : 𝕜) = ⟪U.1.toEuclideanLin x, U.1.toEuclideanLin x⟫_𝕜 :=
        (inner_self_eq_norm_sq_to_K _).symm
      have h2 : (‖x‖ ^ 2 : 𝕜) = ⟪x, x⟫_𝕜 := (inner_self_eq_norm_sq_to_K _).symm
      have h3 : ⟪U.1.toEuclideanLin x, U.1.toEuclideanLin x⟫_𝕜 = ⟪x, x⟫_𝕜 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        change dotProduct (U.1 *ᵥ x.ofLp) (star (U.1 *ᵥ x.ofLp)) = dotProduct x.ofLp (star x.ofLp)
        rw [dotProduct_comm, dotProduct_comm x.ofLp, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one]
      have h4 : ((‖U.1.toEuclideanLin x‖ ^ 2 : ℝ) : 𝕜) = ((‖x‖ ^ 2 : ℝ) : 𝕜) := by
        rw [RCLike.ofReal_pow, RCLike.ofReal_pow, h1, h2, h3]
      exact_mod_cast h4
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hUstar_iso : ∀ x : EuclideanSpace 𝕜 (Fin n), ‖U.1ᴴ.toEuclideanLin x‖ = ‖x‖ := by
    intro x
    have hmul : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    have hcomp : U.1.toEuclideanLin (U.1ᴴ.toEuclideanLin x) = x := by
      calc U.1.toEuclideanLin (U.1ᴴ.toEuclideanLin x)
          = (U.1 * U.1ᴴ).toEuclideanLin x := by
            ext j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        _ = (1 : Matrix (Fin n) (Fin n) 𝕜).toEuclideanLin x := by rw [hmul]
        _ = x := by simp
    rw [← hU_iso (U.1ᴴ.toEuclideanLin x), hcomp]
  apply le_antisymm
  · change ‖(U.1 * A.1 * U.1ᴴ).toEuclideanLin.toContinuousLinearMap‖ ≤ ‖A.1‖
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A.1) fun x => ?_
    have hact : (U.1 * A.1 * U.1ᴴ).toEuclideanLin x =
        U.1.toEuclideanLin (A.1.toEuclideanLin (U.1ᴴ.toEuclideanLin x)) := by
      ext j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    change ‖(U.1 * A.1 * U.1ᴴ).toEuclideanLin x‖ ≤ ‖A.1‖ * ‖x‖
    rw [hact, hU_iso]
    calc ‖A.1.toEuclideanLin (U.1ᴴ.toEuclideanLin x)‖
        ≤ ‖A.1.toEuclideanLin.toContinuousLinearMap‖ * ‖U.1ᴴ.toEuclideanLin x‖ :=
          A.1.toEuclideanLin.toContinuousLinearMap.le_opNorm _
      _ = ‖A.1‖ * ‖x‖ := by rw [hUstar_iso]; rfl
  · change ‖A.1.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖U.1 * A.1 * U.1ᴴ‖
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have hmul : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have hact : U.1.toEuclideanLin (A.1.toEuclideanLin x) =
        (U.1 * A.1 * U.1ᴴ).toEuclideanLin (U.1.toEuclideanLin x) := by
      have hmul_eq : (U.1 * A.1 * U.1ᴴ) * U.1 = U.1 * A.1 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hmul, Matrix.mul_one]
      ext j
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply,
        Matrix.mulVec_mulVec, hmul_eq]
    change ‖A.1.toEuclideanLin x‖ ≤ ‖U.1 * A.1 * U.1ᴴ‖ * ‖x‖
    rw [← hU_iso (A.1.toEuclideanLin x), hact]
    calc ‖(U.1 * A.1 * U.1ᴴ).toEuclideanLin (U.1.toEuclideanLin x)‖
        ≤ ‖(U.1 * A.1 * U.1ᴴ).toEuclideanLin.toContinuousLinearMap‖ * ‖U.1.toEuclideanLin x‖ :=
          (U.1 * A.1 * U.1ᴴ).toEuclideanLin.toContinuousLinearMap.le_opNorm _
      _ = ‖(U.1 * A.1 * U.1ᴴ)‖ * ‖x‖ := by rw [hU_iso]; rfl

/-- Sorted eigenvalues of a monotone diagonal matrix `diag d` equal `d`. -/
lemma sortedEig_diag {d : Fin n → ℝ} (hd : Monotone d) :
    sortedEig (diag (𝕜 := 𝕜) d) = d := by
  -- Use charpoly: both sortedEig (diag d) and d are monotone and have the same multiset of roots!
  -- Actually, even simpler: prove via subspace intersection (exact same 15-line proof as Weyl)!
  funext i
  let A : HermitianMat 𝕜 n := diag d
  let E := EuclideanSpace 𝕜 (Fin n)
  let e := EuclideanSpace.basisFun (Fin n) 𝕜
  let b := sortedBasis A
  -- Show sortedEig A i ≤ d i and d i ≤ sortedEig A i!
  have hAe : ∀ k : Fin n, A.1.toEuclideanLin (e k) = (d k : 𝕜) • e k := by
    intro k; ext j
    simp only [A, diag, e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply,
      Matrix.mulVec_diagonal, EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  have hre_e : ∀ x : E, RCLike.re ⟪x, A.1.toEuclideanLin x⟫_𝕜 = ∑ k : Fin n, d k * ‖⟪e k, x⟫_𝕜‖ ^ 2 := by
    intro x
    have hx : x = ∑ k : Fin n, ⟪e k, x⟫_𝕜 • e k := (e.sum_repr' x).symm
    have hAx : A.1.toEuclideanLin x = ∑ k : Fin n, ((d k : 𝕜) * ⟪e k, x⟫_𝕜) • e k := by
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_smul, hAe, smul_smul, mul_comm]
    have hinner : ⟪x, A.1.toEuclideanLin x⟫_𝕜 =
        ∑ k : Fin n, (d k : 𝕜) * (star ⟪e k, x⟫_𝕜 * ⟪e k, x⟫_𝕜) := by
      rw [hAx, show ⟪x, ∑ k : Fin n, ((d k : 𝕜) * ⟪e k, x⟫_𝕜) • e k⟫_𝕜 =
        ⟪∑ k : Fin n, ⟪e k, x⟫_𝕜 • e k, ∑ k : Fin n, ((d k : 𝕜) * ⟪e k, x⟫_𝕜) • e k⟫_𝕜 from
        congrArg (fun u => ⟪u, _⟫_𝕜) hx]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp e.orthonormal k k), ite_eq_left rfl, mul_one]
        change star ⟪e k, x⟫_𝕜 * ((d k : 𝕜) * ⟪e k, x⟫_𝕜) = _
        ring
      · intro j _ hjk
        rw [inner_smul_left, inner_smul_right, e.orthonormal.2 (Ne.symm hjk), mul_zero, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hinner, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change RCLike.re ((d k : 𝕜) * ((starRingEnd 𝕜) ⟪e k, x⟫_𝕜 * ⟪e k, x⟫_𝕜)) = _
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  -- Helper: given two orthonormal bases with monotone Rayleigh eigenvalues, any two give the same i-th value
  have hle_of : ∀ (b1 b2 : OrthonormalBasis (Fin n) 𝕜 E) (μ1 μ2 : Fin n → ℝ),
      Monotone μ1 → Monotone μ2 →
      (∀ x : E, RCLike.re ⟪x, A.1.toEuclideanLin x⟫_𝕜 = ∑ k : Fin n, μ1 k * ‖⟪b1 k, x⟫_𝕜‖ ^ 2) →
      (∀ x : E, RCLike.re ⟪x, A.1.toEuclideanLin x⟫_𝕜 = ∑ k : Fin n, μ2 k * ‖⟪b2 k, x⟫_𝕜‖ ^ 2) →
      μ1 i ≤ μ2 i := by
    intro b1 b2 μ1 μ2 hμ1 hμ2 hr1 hr2
    let V : Submodule 𝕜 E := Submodule.span 𝕜 (b2 '' { k : Fin n | k ≤ i })
    let W : Submodule 𝕜 E := Submodule.span 𝕜 (b1 '' { k : Fin n | i ≤ k })
    have hV_dim : Module.finrank 𝕜 V = i.1 + 1 := by
      have hli : LinearIndependent 𝕜 (fun k : { k : Fin n // k ≤ i } => b2 k.1) :=
        b2.toBasis.linearIndependent.comp _ Subtype.val_injective
      have hspan : V = Submodule.span 𝕜 (Set.range fun k : { k : Fin n // k ≤ i } => b2 k.1) := by
        dsimp only [V]; congr 1; ext v; simp
      rw [hspan, finrank_span_eq_card hli]
      have hcard : Fintype.card { k : Fin n // k ≤ i } = (Finset.Iic i).card := by
        rw [Fintype.card_subtype]; congr 1; ext k; simp
      rw [hcard, Fin.card_Iic]
    have hW_dim : Module.finrank 𝕜 W = n - i.1 := by
      have hli : LinearIndependent 𝕜 (fun k : { k : Fin n // i ≤ k } => b1 k.1) :=
        b1.toBasis.linearIndependent.comp _ Subtype.val_injective
      have hspan : W = Submodule.span 𝕜 (Set.range fun k : { k : Fin n // i ≤ k } => b1 k.1) := by
        dsimp only [W]; congr 1; ext v; simp
      rw [hspan, finrank_span_eq_card hli]
      have hcard : Fintype.card { k : Fin n // i ≤ k } = (Finset.Ici i).card := by
        rw [Fintype.card_subtype]; congr 1; ext k; simp
      rw [hcard, Fin.card_Ici]
    have hE_dim : Module.finrank 𝕜 E = n := by rw [finrank_euclideanSpace, Fintype.card_fin]
    have hinf_pos : 0 < Module.finrank 𝕜 (V ⊓ W : Submodule 𝕜 E) := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
      have hsup : Module.finrank 𝕜 (V ⊔ W : Submodule 𝕜 E) ≤ Module.finrank 𝕜 E := Submodule.finrank_le _
      have hi := i.2; omega
    have hne_bot : (V ⊓ W : Submodule 𝕜 E) ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hinf_pos; omega
    obtain ⟨v0, hv0_mem, hv0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let x : E := ((‖v0‖⁻¹ : ℝ) : 𝕜) • v0
    have hx_norm : ‖x‖ = 1 := by
      rw [show ‖x‖ = ‖((‖v0‖⁻¹ : ℝ) : 𝕜)‖ * ‖v0‖ from norm_smul _ _,
        RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv0_ne))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0_ne)
    have hxV : x ∈ V := V.smul_mem _ hv0_mem.1
    have hxW : x ∈ W := W.smul_mem _ hv0_mem.2
    have h1 : μ1 i ≤ RCLike.re ⟪x, A.1.toEuclideanLin x⟫_𝕜 := by
      rw [hr1]
      have hparseval : ∑ k : Fin n, ‖⟪b1 k, x⟫_𝕜‖ ^ 2 = 1 := by
        have h := b1.sum_sq_norm_inner_right x; rw [hx_norm, one_pow] at h; exact h
      calc μ1 i = μ1 i * ∑ k : Fin n, ‖⟪b1 k, x⟫_𝕜‖ ^ 2 := by rw [hparseval, mul_one]
        _ = ∑ k : Fin n, μ1 i * ‖⟪b1 k, x⟫_𝕜‖ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ k : Fin n, μ1 k * ‖⟪b1 k, x⟫_𝕜‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases hik : i ≤ k
            · exact mul_le_mul_of_nonneg_right (hμ1 hik) (sq_nonneg _)
            · push Not at hik
              have horth : ⟪b1 k, x⟫_𝕜 = 0 := by
                refine Submodule.span_induction (p := fun u _ => ⟪b1 k, u⟫_𝕜 = 0) ?_ ?_ ?_ ?_ hxW
                · rintro _ ⟨j, hj, rfl⟩; exact b1.orthonormal.2 (ne_of_lt (lt_of_lt_of_le hik hj))
                · simp
                · intro u1 u2 _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
                · intro c u _ hu; rw [inner_smul_right, hu, mul_zero]
              rw [horth, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]
    have h2 : RCLike.re ⟪x, A.1.toEuclideanLin x⟫_𝕜 ≤ μ2 i := by
      rw [hr2]
      have hparseval : ∑ k : Fin n, ‖⟪b2 k, x⟫_𝕜‖ ^ 2 = 1 := by
        have h := b2.sum_sq_norm_inner_right x; rw [hx_norm, one_pow] at h; exact h
      calc ∑ k : Fin n, μ2 k * ‖⟪b2 k, x⟫_𝕜‖ ^ 2
          ≤ ∑ k : Fin n, μ2 i * ‖⟪b2 k, x⟫_𝕜‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases hki : k ≤ i
            · exact mul_le_mul_of_nonneg_right (hμ2 hki) (sq_nonneg _)
            · push Not at hki
              have horth : ⟪b2 k, x⟫_𝕜 = 0 := by
                refine Submodule.span_induction (p := fun u _ => ⟪b2 k, u⟫_𝕜 = 0) ?_ ?_ ?_ ?_ hxV
                · rintro _ ⟨j, hj, rfl⟩; exact b2.orthonormal.2 (ne_of_gt (lt_of_le_of_lt hj hki))
                · simp
                · intro u1 u2 _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
                · intro c u _ hu; rw [inner_smul_right, hu, mul_zero]
              rw [horth, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]
        _ = μ2 i * ∑ k : Fin n, ‖⟪b2 k, x⟫_𝕜‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = μ2 i := by rw [hparseval, mul_one]
    exact h1.trans h2
  exact le_antisymm
    (hle_of b e (sortedEig A) d (sortedEig_monotone A) hd (re_inner_eq_sum_sortedEig A) hre_e)
    (hle_of e b d (sortedEig A) hd (sortedEig_monotone A) hre_e (re_inner_eq_sum_sortedEig A))

end HermitianMat

/-! ### The Matrix Polynomial Map `matPoly P A = p(A)` -/

/-- Evaluate a real polynomial `P.p` on an `n × n` Hermitian matrix `A`. -/
noncomputable def matPoly (P : OddPosLeadPoly) (A : HermitianMat 𝕜 n) : HermitianMat 𝕜 n :=
  ⟨Polynomial.aeval A.1 (P.p.map (algebraMap ℝ 𝕜)), by
    -- Prove p(A) is Hermitian by induction on P.p (or directly from A.2 via star_aeval)!
    rw [Matrix.IsHermitian]
    have hstar : ∀ q : ℝ[X], (Polynomial.aeval A.1 (q.map (algebraMap ℝ 𝕜)))ᴴ =
        Polynomial.aeval A.1 (q.map (algebraMap ℝ 𝕜)) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 =>
        rw [Polynomial.map_add, map_add, Matrix.conjTranspose_add, ih1, ih2]
      | monomial k r =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_pow, A.2.eq]
        simp [RCLike.star_def]
    exact hstar P.p⟩

/-- Spectral calculus for `matPoly`: `matPoly P (A.conj U) = (matPoly P A).conj U`. -/
lemma matPoly_conj (P : OddPosLeadPoly) (U : Matrix.unitaryGroup (Fin n) 𝕜) (A : HermitianMat 𝕜 n) :
    matPoly P (A.conj U) = (matPoly P A).conj U := by
  apply Subtype.ext
  change Polynomial.aeval (U.1 * A.1 * U.1ᴴ) (P.p.map (algebraMap ℝ 𝕜)) =
    U.1 * Polynomial.aeval A.1 (P.p.map (algebraMap ℝ 𝕜)) * U.1ᴴ
  have hmul : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hmul2 : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hpow : ∀ k : ℕ, (U.1 * A.1 * U.1ᴴ) ^ k = U.1 * A.1 ^ k * U.1ᴴ := by
    intro k
    induction k with
    | zero => simp [hmul2]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      calc U.1 * A.1 ^ k * U.1ᴴ * (U.1 * A.1 * U.1ᴴ)
          = U.1 * A.1 ^ k * (U.1ᴴ * U.1) * A.1 * U.1ᴴ := by simp [Matrix.mul_assoc]
        _ = U.1 * (A.1 ^ k * A.1) * U.1ᴴ := by rw [hmul, Matrix.mul_one]; simp [Matrix.mul_assoc]
  have hgen : ∀ q : ℝ[X], Polynomial.aeval (U.1 * A.1 * U.1ᴴ) (q.map (algebraMap ℝ 𝕜)) =
      U.1 * Polynomial.aeval A.1 (q.map (algebraMap ℝ 𝕜)) * U.1ᴴ := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      rw [Polynomial.map_add, map_add, map_add, ih1, ih2, Matrix.mul_add, Matrix.add_mul]
    | monomial k r =>
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, hpow k,
        Matrix.mul_smul, Matrix.smul_mul]
  exact hgen P.p

/-- Action of `matPoly` on diagonal Hermitian matrices: `matPoly P (diag d) = diag (P.p.eval ∘ d)`. -/
lemma matPoly_diag (P : OddPosLeadPoly) (d : Fin n → ℝ) :
    matPoly P (HermitianMat.diag (𝕜 := 𝕜) d) = HermitianMat.diag (fun i => P.p.eval (d i)) := by
  apply Subtype.ext
  change Polynomial.aeval (Matrix.diagonal fun i => (d i : 𝕜)) (P.p.map (algebraMap ℝ 𝕜)) =
    Matrix.diagonal fun i => ((P.p.eval (d i) : ℝ) : 𝕜)
  have hgen : ∀ q : ℝ[X],
      Polynomial.aeval (Matrix.diagonal fun i => (d i : 𝕜)) (q.map (algebraMap ℝ 𝕜)) =
        Matrix.diagonal fun i => ((q.eval (d i) : ℝ) : 𝕜) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      rw [Polynomial.map_add, map_add, ih1, ih2]
      ext i j; by_cases hij : i = j <;> simp [hij]
    | monomial k r =>
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, Matrix.diagonal_pow, ← Matrix.diagonal_smul]
      congr 1; ext i; simp [Polynomial.eval_monomial]
  exact hgen P.p

/-- Continuity of `matPoly P : HermitianMat 𝕜 n → HermitianMat 𝕜 n`. -/
lemma continuous_matPoly (P : OddPosLeadPoly) :
    Continuous (matPoly (𝕜 := 𝕜) (n := n) P) := by
  refine Continuous.subtype_mk ?_ _
  have hgen : ∀ q : ℝ[X], Continuous (fun A : Matrix (Fin n) (Fin n) 𝕜 =>
      Polynomial.aeval A (q.map (algebraMap ℝ 𝕜))) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      have : (fun A : Matrix (Fin n) (Fin n) 𝕜 =>
          Polynomial.aeval A ((p1 + p2).map (algebraMap ℝ 𝕜))) =
          fun A => Polynomial.aeval A (p1.map (algebraMap ℝ 𝕜)) +
            Polynomial.aeval A (p2.map (algebraMap ℝ 𝕜)) := by
        ext A; rw [Polynomial.map_add, map_add]
      rw [this]; exact ih1.add ih2
    | monomial k r =>
      have : (fun A : Matrix (Fin n) (Fin n) 𝕜 =>
          Polynomial.aeval A ((Polynomial.monomial k r).map (algebraMap ℝ 𝕜))) =
          fun A => ((r : 𝕜) • (A ^ k)) := by
        ext A
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rw [this]
      exact (continuous_pow k).const_smul (r : 𝕜)
  exact (hgen P.p).comp continuous_subtypeVal

/-- Surjectivity of `matPoly P : HermitianMat 𝕜 n → HermitianMat 𝕜 n` (by spectral calculus). -/
lemma surjective_matPoly (P : OddPosLeadPoly) :
    Function.Surjective (matPoly (𝕜 := 𝕜) (n := n) P) := by
  intro Y
  have hpre : ∀ i : Fin n, ∃ u : ℝ, P.p.eval u = HermitianMat.sortedEig Y i :=
    fun i => P.eval_surjective (HermitianMat.sortedEig Y i)
  choose u hu using hpre
  refine ⟨(HermitianMat.diag u).conj (HermitianMat.sortedUnitary Y), ?_⟩
  rw [matPoly_conj, matPoly_diag]
  have hdiag : HermitianMat.diag (𝕜 := 𝕜) (fun i => P.p.eval (u i)) =
      HermitianMat.diag (HermitianMat.sortedEig Y) := by
    congr 1; funext i; exact hu i
  rw [hdiag, ← HermitianMat.spectral_eq_conj_sortedDiag Y]

end StructureCompetition.MatrixPolynomial
