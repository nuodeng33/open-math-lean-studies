module

public import LogRank.SquareSlotExchange

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {M : Matrix I J ℝ}
    {P Q : Matrix I I ℝ} {t s : ℝ}

theorem shrink_normal (h : Shrink M t P) : M * Mᵀ * (1-P) = t • P := by
  apply Matrix.mulVec_injective
  funext v
  rw [← mulVec_mulVec,← mulVec_mulVec,sub_mulVec,one_mulVec,smul_mulVec,h.normal]

theorem shrink_reverse (h : Shrink M t P) : (1-P) * (M*Mᵀ) = t • P := by
  simpa only [transpose_mul,transpose_sub,transpose_one,transpose_transpose,
    transpose_smul,h.symmetric] using congrArg Matrix.transpose (shrink_normal h)

/-- A bounded preimage matrix for the entire regularized range. -/
theorem shrink_factor (h : Shrink M t P) :
    ∃ C : Matrix J I ℝ, M*C = P ∧ Cost C t⁻¹ := by
  refine ⟨t⁻¹ • (Mᵀ * (1-P)), ?_, ?_⟩
  · rw [Matrix.mul_smul,← Matrix.mul_assoc,shrink_normal h,inv_smul_smul₀ h.pos.ne']
  intro x
  rw [smul_mulVec,en_factor,← mulVec_mulVec,sub_mulVec,one_mulVec]
  have hb := h.minimal x x
  rw [sub_self,mulVec_zero,show en (0 : J → ℝ) = 0 from zero_dotProduct _,zero_add] at hb
  have hl : en (Mᵀ *ᵥ (x-P *ᵥ x)) ≤ t * en x :=
    (le_add_of_nonneg_right (mul_nonneg h.pos.le (en_nn _))).trans hb
  apply (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans_eq
  rw [sq,← mul_assoc, mul_assoc t⁻¹ t⁻¹ t, inv_mul_cancel₀ h.pos.ne',mul_one]

theorem shrink_ratio (h : Shrink M t P) (g : Shrink M s Q) :
    Q * (1-((1-s/t) • (1-P))) = P := by
  have he : t • ((1-Q) * P) = s • (Q*(1-P)) := by
    rw [← Matrix.mul_smul,← shrink_normal h,← Matrix.mul_assoc,shrink_reverse g,
      Matrix.smul_mul]
  have hr : (1-Q) * P = (s/t) • (Q*(1-P)) := by
    rw [div_eq_inv_mul,mul_smul,← he,inv_smul_smul₀ h.pos.ne']
  rw [Matrix.sub_mul,Matrix.one_mul] at hr
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,sub_smul,one_smul,← hr,
    Matrix.mul_sub,Matrix.mul_one]
  abel

theorem shrink_leftover (h : Shrink M t P) (c : J → ℝ) :
    en (M *ᵥ c - P *ᵥ M *ᵥ c) ≤ t * en c := by
  have he := h.approx (M *ᵥ c) c
  rwa [sub_self,show en (0 : I → ℝ) = 0 from zero_dotProduct _,zero_add] at he

theorem shrink_segment (h : Shrink M t P) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Moment.Contractive (1-u • (1-P)) := by
  intro x
  change en ((1-u • (1-P)) *ᵥ x) ≤ en x
  rw [sub_mulVec,one_mulVec,smul_mulVec,sub_mulVec,one_mulVec,en_sub,en_factor,
    dotProduct_smul,smul_eq_mul]
  have he : en (x-P *ᵥ x) ≤ x ⬝ᵥ (x-P *ᵥ x) := by
    have hp := h.positive x
    rw [sub_dotProduct] at hp
    rw [en_sub,dotProduct_sub]
    unfold en
    linarith
  have hh : u^2 * en (x-P *ᵥ x) ≤ u * (x ⬝ᵥ (x-P *ᵥ x)) :=
    mul_le_mul (by nlinarith) he (en_nn _) hu
  linarith [mul_nonneg hu ((en_nn _).trans he)]


structure FilterStep (M : Matrix I J ℝ) (t : ℝ) (P : Matrix I I ℝ) : Prop where
  pos : 0 < t
  short : Moment.Contractive P
  symm : Pᵀ = P
  res : ∀ c, en (M *ᵥ c - P *ᵥ M *ᵥ c) ≤ t * en c

theorem step_of_shrink (h : Shrink M t P) : FilterStep M t P :=
  ⟨h.pos,h.short,h.symmetric,shrink_leftover h⟩

theorem step_factor (h : Shrink M t P) (g : Shrink M s Q) (hst : s ≤ t) :
    ∃ F, FilterStep M t F ∧ Q*F = P := by
  have hu : 0 ≤ 1-s/t := sub_nonneg.mpr ((div_le_one h.pos).mpr hst)
  have hv : 1-s/t ≤ 1 := sub_le_self _ (div_nonneg g.pos.le h.pos.le)
  refine ⟨_,⟨h.pos,shrink_segment h hu hv,?_,?_⟩,shrink_ratio h g⟩
  · rw [transpose_sub,transpose_one,transpose_smul,transpose_sub,transpose_one,h.symmetric]
  intro c
  rw [sub_mulVec,one_mulVec,smul_mulVec,sub_mulVec,one_mulVec,sub_sub_cancel,en_factor]
  exact (mul_le_of_le_one_left (en_nn _) (by nlinarith : (1-s/t)^2 ≤ 1)).trans
    (shrink_leftover h c)

end LogRank.Square
