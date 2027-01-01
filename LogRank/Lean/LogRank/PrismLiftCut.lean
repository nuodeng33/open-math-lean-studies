module

public import LogRank.PrismLiftGram

/-! One subspace handles all the right singular tails without a basis-by-basis union. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PrismLift

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K e q m : ℕ}

variable {H L Z I Y : Type} [Fintype H] [Fintype L] [Fintype Z] [Fintype I]
    {Q : Matrix Z (H × L) ℝ} {U : Finset Y}

open Compression Module

theorem cut (A : Matrix L I ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hm : Angle.mass A ≤ (m:ℝ) * δ) :
    ∃ W : Angle.Functions L, ∃ P : Angle.Frame W, finrank ℝ W ≤ m ∧
      ∀ w : L → ℝ, test Aᵀ (w - P.op *ᵥ w) ≤ δ * (w ⬝ᵥ w) := by
  obtain ⟨C,T,he,ht⟩ := cut_rank_gram A hδ hm
  obtain ⟨P⟩ := Angle.frameOfSpace (LinearMap.range C.mulVecLin)
  refine ⟨_,P,?_,?_⟩
  · rw [Matrix.finrank_range_mulVecLin]
    simpa only [Fintype.card_fin] using C.rank_le_card_width
  intro w
  have hz := residual_zero C P w
  have hT := test_cov Tᵀ (w - P.op *ᵥ w)
  rw [transpose_transpose] at hT
  rw [test_cov,transpose_transpose,he,add_mulVec,← mulVec_mulVec,hz,mulVec_zero,
    zero_add,← hT]
  exact (ht.transp hδ _).trans (mul_le_mul_of_nonneg_left (residual_en P w) hδ)

theorem cut_family {δ : ℝ} (hδ : 0 ≤ δ) (B : Y → Matrix H L ℝ)
    (hm : (listRank (fun i => flat (B i)):ℝ) ≤ (m:ℝ) * δ) :
    ∃ W : Angle.Functions L, ∃ P : Angle.Frame W, finrank ℝ W ≤ m ∧
      ∀ i, flat (B i) ⬝ᵥ flat (B i) ≤ 1 → ∀ w : L → ℝ,
        test (B i) (w - P.op *ᵥ w) ≤ δ * (w ⬝ᵥ w) := by
  obtain ⟨A,hA,h⟩ := aggregate B
  obtain ⟨W,P,hw,hc⟩ := cut A hδ (hA.trans_le hm)
  exact ⟨W,P,hw,fun i hi w => (h i hi _).trans (hc w)⟩

theorem right_family {B : Y → Matrix H L ℝ} (hK : 0 < K)
    (hr : listRank (fun i => flat (B i)) ≤ K^q) :
    ∃ W : Angle.Functions L, ∃ P : Angle.Frame W, finrank ℝ W ≤ K^(q+2400) ∧
      ∀ i, flat (B i) ⬝ᵥ flat (B i) ≤ 1 → ∀ w : L → ℝ,
        test (B i) (w - P.op *ᵥ w) ≤ 1/(K:ℝ)^2400 * (w ⬝ᵥ w) := by
  apply cut_family (by positivity)
  apply (Nat.cast_le (α := ℝ) |>.mpr hr).trans_eq
  rw [Nat.cast_pow,Nat.cast_pow,pow_add,mul_assoc,mul_one_div,div_self (by positivity),mul_one]

end LogRank.PrismLift
