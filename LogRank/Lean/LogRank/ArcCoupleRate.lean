module

public import LogRank.ArcSwap
public import LogRank.ArcGateDial

/-! The two arms of a dial obey the same change-of-scale estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc.Swap

open Equiv Finset Real Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z U V : Type} [Fintype Z] [Fintype U] [Fintype V] {d k h n m s : ℕ}
    {H G J : Op Z d} {f : Coef Z d} {r t u a b C X : ℝ}

open GateProof

theorem dial_product (hG : Gᵀ = G) (gG : G*G = G) (hJ : Jᵀ = J)
    (gJ : J*J = J) (hg : G*J = G) (t u : ℝ) :
    dial G J t * dial G J u = dial G J (t*u) := by
  apply arms_ext
  · rw [← Matrix.mul_assoc,first_dial,Matrix.mul_assoc,first_dial,← Matrix.mul_assoc,
      patch_compose gG gJ hg (nested_rev hG hJ hg),first_dial]
  rw [← Matrix.mul_assoc,next_dial,Matrix.mul_assoc,next_dial,← Matrix.mul_assoc,
    Matrix.smul_mul,Matrix.mul_smul,kron_comp,gJ,smul_smul,next_dial]

theorem dial_cost (hG : Gᵀ = G) (gG : G*G = G) (hJ : Jᵀ = J)
    (gJ : J*J = J) (hg : G*J = G) (hu : 1 ≤ u) :
    Cost (dial G J u) (u^2) := by
  have hp := patch_rate_cost (zero_le_one.trans hu) hG gG hJ gJ hg
  rw [max_eq_right hu,patch_symmetric hG hJ] at hp
  have hj := cost_one (proj_contractive hJ gJ)
  have hq : Cost (kronecker J J) 1 := by simpa only [one_mul] using hj.kron hj zero_le_one
  intro x
  have h₁ : firstArm Z d *ᵥ (dial G J u *ᵥ x) =
      patch G J u *ᵥ (firstArm Z d *ᵥ x) := by
    rw [mulVec_mulVec,first_dial,← mulVec_mulVec]
  have h₂ : nextArm Z d *ᵥ (dial G J u *ᵥ x) =
      u • (kronecker J J *ᵥ (nextArm Z d *ᵥ x)) := by
    rw [mulVec_mulVec,next_dial,← mulVec_mulVec,smul_mulVec]
  have hs (v : Branch Z d → ℝ) :
      en v = en (firstArm Z d *ᵥ v) + en (nextArm Z d *ᵥ v) := by
    rw [firstArm_apply,nextArm_apply,en_sum,Fintype.sum_sum_type,en_sum,en_sum]
  rw [hs,hs x,h₁,h₂,en_factor,mul_add]
  exact add_le_add (hp _) (mul_le_mul_of_nonneg_left ((hq _).trans_eq (one_mul _)) (sq_nonneg u))

theorem dial_rate (hG : Gᵀ = G) (gG : G*G = G) (hJ : Jᵀ = J)
    (gJ : J*J = J) (hg : G*J = G) :
    Rate (fun u => bundle Z d * dial G J u) := by
  intro u t ht htu
  have ht' := zero_lt_one.trans_le ht
  have hu : 1 ≤ u/t := (one_le_div ht').mpr htu
  refine ⟨(dial G J (u/t))ᵀ,(dial_cost hG gG hJ gJ hg hu).transp (sq_nonneg _),?_⟩
  rw [transpose_transpose,Matrix.mul_assoc,dial_product hG gG hJ gJ hg,mul_div_cancel₀ _ ht'.ne']

theorem bundle_zero (G J : Op Z d) (u : ℝ) (i : Branch Z d) :
    (bundle Z d * dial G J u) (empty Z d) i = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun j _ => mul_eq_zero_of_left ?_ _
  cases j with
  | inl j =>
    change stem Z d (empty Z d) j = _
    rw [stem,diagonal_mul]
    simp [present]
  | inr j =>
    exact forked_zero_lt_two (empty Z d) (by simp [empty]) j

end LogRank.Square.Fast.Arc.Swap
