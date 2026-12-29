module

public import LogRank.ProductRateSmall

/-! The interpolation price leaves a strict gap between the two normalized moments. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ProductRate

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real JointPick PairLaw PairEstimate
variable {a b c e p θ δ t μ : ℝ}

set_option exponentiation.threshold 2000

theorem portion_pos (k : ℕ) : 0 < portion k := by unfold portion; positivity

theorem portion_one (k : ℕ) : portion k ≤ 1 := by
  unfold portion
  rw [div_le_iff₀ (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℝ) k]

theorem err_small (hk : 64 ≤ k) : err k ≤ 1/4 := by
  apply le_trans (pow_le_of_le_one (step_pos hk).le (step_one hk) (by decide : 200 ≠ 0))
  exact (step_small hk).trans (by norm_num)

theorem portion_gap (hk : 64 ≤ k) : 256*err k ≤ portion k^2 := by
  have h : (64:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hu : (1:ℝ) ≤ k := by linarith
  rw [portion,div_pow,one_pow,err,step,inv_pow,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans (b := 256*(4*(k:ℝ))^2)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by norm_num)
  apply le_trans _ (pow_le_pow_right₀ hu (by decide : 4 ≤ 200))
  have hx := pow_le_pow_left₀ (by norm_num) h 2
  norm_num at hx
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg (k:ℝ))]

theorem strict (hk : 64 ≤ k) :
    (2*((k:ℝ)+1))*(2*((k:ℝ)+1))*step k^20 < (portion k^2/64)^3 := by
  have h : (64:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hu : (1:ℝ) ≤ k := by linarith
  have hx : (2*((k:ℝ)+1))^8 * 64^3 < (k:ℝ)^20 := by
    apply lt_of_le_of_lt (b := (4*(k:ℝ))^8 * 64^3)
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by norm_num)
    rw [mul_pow,show 20=8+12 by decide,pow_add,mul_comm _ (64^3:ℝ),
      ← mul_assoc]
    rw [mul_comm ((k:ℝ)^8) ((k:ℝ)^12)]
    exact mul_lt_mul_of_pos_right (by
      norm_num
      exact lt_of_lt_of_le (by norm_num : (17179869184:ℝ) < 64^12)
        (pow_le_pow_left₀ (by norm_num) h 12)) (by positivity)
  unfold portion step
  field_simp
  linarith only [hx]

end LogRank.ProductRate
