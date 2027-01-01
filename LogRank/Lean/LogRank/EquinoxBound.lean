module

public import LogRank.EquinoxLower

/-! Every label has squared norm at most one plus twice the reciprocal of the score parameter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


open Moment
variable [Fintype H] [Fintype J] {x : X → H → ℝ} {y : Y → H → ℝ}

theorem Aligned.left_cap (h : Aligned f U T x y) (hp : Peak f L U T)
    (i : X) (hi : i ∈ U) : en (x i) ≤ 1 + 2/L := by
  have hs := erase_sum hi h.left
  have h₀ := hp.pos
  have hh : (U.card:ℝ) = ((U.erase i).card:ℝ) + 1 := by
    exact_mod_cast (card_erase_add_one hi).symm
  by_cases hv : (U.erase i).Nonempty
  · have ht := card_real hv
    have h₁ := Real.log_le_sub_one_of_pos (div_pos (card_real h.row) ht)
    have h₂ : ((U.erase i).card:ℝ) * log ((U.card:ℝ)/(U.erase i).card) ≤ 1 := by
      have hk := mul_le_mul_of_nonneg_left h₁ ht.le
      rw [mul_sub,mul_div_cancel₀ _ ht.ne', mul_one] at hk
      exact hk.trans (by linarith only [hh])
    have h₃ := mul_le_mul_of_nonneg_left
      (h.left_lower hp hv (erase_subset _ _)) ht.le
    have he := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂
      (by norm_num : (0:ℝ) ≤ 2)) h₀.le
    rw [mul_sub,mul_one,← mul_div_assoc] at h₃
    rw [mul_left_comm ((U.erase i).card:ℝ) 2] at h₃
    rw [mul_one] at he
    linarith only [hs,hh,h₃,he]
  rw [not_nonempty_iff_eq_empty] at hv
  rw [hv,card_empty,Nat.cast_zero,zero_mul,zero_add] at hs
  rw [hv,card_empty,Nat.cast_zero,zero_add] at hh
  rw [hs,hh]
  exact le_add_of_nonneg_right (by positivity)

theorem Aligned.right_cap (h : Aligned f U T x y) (hp : Peak f L U T)
    (j : Y) (hj : j ∈ T) : en (y j) ≤ 1 + 2/L := h.swap.left_cap hp.swap j hj

end LogRank.Equinox
