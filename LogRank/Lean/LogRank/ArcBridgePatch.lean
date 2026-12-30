module

public import LogRank.ArcBridgeBase

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d : ℕ} {G J : Op Z d} {u u' t : ℝ}

theorem patch_compose (gG : G*G = G) (gJ : J*J = J) (hg : G*J = G)
    (hj : J*G = G) (a b : ℝ) :
    patch G J a * patch G J b = patch G J (a*b) := by
  have h₁ : (J-G)*G = 0 := by rw [Matrix.sub_mul,hj,gG,sub_self]
  have h₂ : G*(J-G) = 0 := by rw [Matrix.mul_sub,hg,gG,sub_self]
  rw [patch,patch,patch,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,gG,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,h₁,h₂,
    nested_diff gG gJ hg hj,smul_zero,smul_zero,add_zero,zero_add,smul_smul]

omit [Fintype Z] in
theorem patch_symmetric (hG : Gᵀ = G) (hJ : Jᵀ = J) (t : ℝ) :
    (patch G J t)ᵀ = patch G J t := by
  rw [patch,transpose_add,transpose_smul,transpose_sub,hG,hJ]

theorem patch_rate_cost (ht : 0 ≤ t) (hG : Gᵀ = G) (gG : G*G = G)
    (hJ : Jᵀ = J) (gJ : J*J = J) (hg : G*J = G) :
    Cost (patch G J t)ᵀ ((max 1 t)^2) := by
  intro v
  change Moment.test (patch G J t)ᵀ v ≤ _ * (v ⬝ᵥ v)
  have hp := Moment.test_nonneg (J-G) v
  rw [Moment.test_cov,transpose_sub,hG,hJ,nested_diff gG gJ hg (nested_rev hG hJ hg)] at hp
  have hq := Moment.test_nonneg G v
  rw [Moment.test_cov,hG,gG] at hq
  rw [Moment.test_cov,transpose_transpose,nested_patch hG gG hJ gJ hg,add_mulVec,
    smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  have hv := project_le hJ gJ v
  have hx : v ⬝ᵥ G *ᵥ v + v ⬝ᵥ (J-G) *ᵥ v ≤ v ⬝ᵥ v := by
    rw [sub_mulVec,dotProduct_sub]
    linarith only [hv]
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left hq (one_le_pow₀ (le_max_left _ _)))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht (le_max_right _ _) _) hp)

def bridgeWeight (G J : Op Z d) (v : ℝ) : Bi Z d :=
  (1/2:ℝ) • (G * Arc.link Z d *
    (kronecker (patch G J v⁻¹) (patch G J v⁻¹) - kronecker G G))

theorem bridge_first (hu' : 1 ≤ u') (hG : Gᵀ = G) (gG : G*G = G)
    (hJ : Jᵀ = J) (gJ : J*J = J) (hg : G*J = G) :
    stem Z d * patch G J u =
      stem Z d * patch G J u' * patch G J (u/u') := by
  rw [Matrix.mul_assoc,patch_compose gG gJ hg (nested_rev hG hJ hg),
    mul_div_cancel₀ _ (zero_lt_one.trans_le hu').ne']

theorem bridge_second (hu' : 1 ≤ u') (hG : Gᵀ = G) (gG : G*G = G)
    (hJ : Jᵀ = J) (gJ : J*J = J) (hg : G*J = G) :
    bridgeStep G J = probePair (stem Z d * patch G J u') * (bridgeWeight G J u')ᵀ := by
  have hv : kronecker (patch G J u') (patch G J u') =
      (kronecker (patch G J u') (patch G J u'))ᵀ := by
    change _ = kronecker (patch G J u')ᵀ (patch G J u')ᵀ
    rw [patch_symmetric hG hJ]
  have hc : patch G J u'⁻¹ * patch G J u' = J := by
    rw [patch_compose gG gJ hg (nested_rev hG hJ hg),
      inv_mul_cancel₀ (zero_lt_one.trans_le hu').ne',patch,one_smul]
    abel
  rw [bridge_identity hG gG hg,probePair,← GateProof.kron_comp,
    ← Matrix.mul_assoc,← forked,Matrix.mul_assoc (forked Z d),hv,← transpose_mul,
    bridgeWeight,Matrix.smul_mul,Matrix.mul_assoc (G * Arc.link Z d),
    Matrix.sub_mul,GateProof.kron_comp,GateProof.kron_comp,hc,GateProof.patch_keep gG hg]

end LogRank.Square.Fast.Arc
