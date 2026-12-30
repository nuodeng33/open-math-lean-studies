module

public import LogRank.ArcCoupleRate

/-! Each second arm reappears as a pair of first arms after applying
the inverse scale. No term on the empty word is introduced. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc.Swap

open Equiv Finset Real Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z U V : Type} [Fintype Z] [Fintype U] [Fintype V] {d k h n m s : ℕ}
    {H G J : Op Z d} {f : Coef Z d} {r t u a b C X : ℝ}

open GateProof

theorem bundle_expand (G J : Op Z d) (u : ℝ) :
    bundle Z d * dial G J u =
      stem Z d * patch G J u * firstArm Z d +
        u • (forked Z d * kronecker J J * nextArm Z d) := by
  have hb : bundle Z d = stem Z d * firstArm Z d + forked Z d * nextArm Z d := by
    apply mulVec_injective
    funext x
    rw [bundle,Matrix.fromCols_mulVec,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,
      firstArm_apply,nextArm_apply]
    rfl
  rw [hb,Matrix.add_mul,Matrix.mul_assoc,first_dial,Matrix.mul_assoc (forked Z d),
    next_dial,← Matrix.mul_assoc (stem Z d),← Matrix.mul_assoc (forked Z d),
    Matrix.mul_smul,Matrix.smul_mul]

theorem bundle_old (hG : Gᵀ = G) (gG : G*G = G) (hJ : Jᵀ = J)
    (gJ : J*J = J) (hg : G*J = G) (hu : 1 ≤ u) :
    bundle Z d * dial G J u * ((firstArm Z d)ᵀ * patch G J u⁻¹) = stem Z d * J := by
  have h₁ : firstArm Z d * (firstArm Z d)ᵀ = 1 := by
    ext i j
    simp [Matrix.mul_apply,Fintype.sum_sum_type,firstArm,Matrix.one_apply]
  have h₂ : nextArm Z d * (firstArm Z d)ᵀ = 0 := by
    ext i j
    simp [Matrix.mul_apply,Fintype.sum_sum_type,firstArm,nextArm]
  rw [bundle_expand,← Matrix.mul_assoc,Matrix.add_mul,
    Matrix.mul_assoc _ (firstArm Z d),h₁,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_assoc _ (nextArm Z d),h₂,Matrix.mul_zero,smul_zero,add_zero,Matrix.mul_assoc,
    patch_inverse hG gG hJ gJ hg hu]

theorem bundle_step (hG : Gᵀ = G) (gG : G*G = G) (hJ : Jᵀ = J)
    (gJ : J*J = J) (hg : G*J = G) (hu : 1 ≤ u) :
    Step (bundle Z d * dial G J u) (stem Z d * patch G J u) u := by
  let T := (firstArm Z d)ᵀ * patch G J u⁻¹
  let M := bundle Z d * dial G J u
  have ht : Cost Tᵀ 1 := by
    unfold T
    rw [transpose_mul,transpose_transpose]
    simpa only [one_mul] using (inverse_cost hG gG hJ gJ hg hu).comp (first_cost Z d) zero_le_one
  let R := kronecker T T * nextArm Z d
  have hr : Cost Rᵀ 1 := by
    have h₁ : Cost T 1 := by simpa using ht.transp zero_le_one
    have h₂ : Cost R 1 := by
      simpa only [one_mul] using (h₁.kron h₁ zero_le_one).comp (next_cost Z d) (by norm_num)
    exact h₂.transp zero_le_one
  refine ⟨(firstArm Z d)ᵀ, u • Rᵀ, (first_cost Z d).transp zero_le_one,?_,?_⟩
  · intro x
    rw [smul_mulVec,en_factor]
    exact (mul_le_mul_of_nonneg_left ((hr _).trans_eq (one_mul _)) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (sq_nonneg u) (by norm_num)) (en_nn _))
  have hm : binary M * R = forked Z d * kronecker J J * nextArm Z d := by
    unfold R
    rw [← Matrix.mul_assoc,binary_move,show M*T = stem Z d * J from
      bundle_old hG gG hJ gJ hg hu,binary,← GateProof.kron_comp,
      ← Matrix.mul_assoc (cut Z d)ᵀ]
    rfl
  rw [transpose_transpose,transpose_smul,transpose_transpose,Matrix.mul_smul,hm]
  exact bundle_expand G J u

end LogRank.Square.Fast.Arc.Swap
