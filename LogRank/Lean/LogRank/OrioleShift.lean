module

public import LogRank.OrioleUniform

/-! Remove the harmless shifts in the logarithms while tracking the additive cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Oriole

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v z₀ B C G K : ℕ}
    {f : X → Y → Bool} {c : ℝ}
open RillRun (grades slot charge updated grade_scaled grade_shift grade_enough slot_large grades_large)


theorem shift_aux {U J : ℝ} (hu : 1/2 ≤ U) (hj : 2 ≤ J) (hh : J ≤ U+3) :
    √(J * log J) ≤ √(U * log U) + 5 * √U ∧ √J ≤ 3 * √U := by
  have h₀ : 0 < U := by linarith only [hu]
  have h₁ : 0 < J := by linarith only [hj]
  have h₂ : J ≤ 2^3 * U := by linarith only [hu,hh]
  have hl : log J ≤ log U + 3 := by
    have hx := log_le_log h₁ h₂
    rw [log_mul (by positivity) h₀.ne',log_pow,Nat.cast_ofNat] at hx
    linarith only [hx,log_two_lt_d9]
  have ht : J * log J ≤ U*log U + 25*U := by
    apply (mul_le_mul hh hl (log_nonneg (by linarith only [hj])) (by positivity)).trans
    linarith only [log_le_sub_one_of_pos h₀,hu]
  constructor
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity,ht.trans ?_⟩
    rw [add_sq,mul_pow (5:ℝ),Real.sq_sqrt h₀.le]
    linarith only [(show U * log U ≤ √(U * log U)^2 by rw [Real.sq_sqrt']; exact le_max_left _ _),
      show 0 ≤ 2*√(U * log U)*(5*√U) by positivity]
  rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt h₀.le]
  exact ⟨by positivity,by linarith only [h₂,h₀]⟩

theorem shift {R a : ℝ} (hr : 2 ≤ R) (ha : 16 ≤ a) :
    let U := log R
    let J := 2+log (R+1)
    √8 * √(J*log J) + a*√J ≤ √8 * √(U*log U) + 4*a*√U := by
  intro U J
  have hp : 0 < R := by linarith only [hr]
  have hu : 1/2 ≤ U := (by linarith only [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2).trans
    (log_le_log (by norm_num) hr)
  have hj : 2 ≤ J := le_add_of_nonneg_right (log_nonneg (by linarith only [hr]))
  have hh : J ≤ U+3 := by
    have h := log_le_log (by positivity : 0 < R+1)
      (show R+1 ≤ 2*R by linarith only [hr])
    rw [log_mul (by norm_num) hp.ne'] at h
    unfold J U
    linarith only [h,log_two_lt_d9]
  obtain ⟨hs,ht⟩ := shift_aux hu hj hh
  have he : 5*√(8:ℝ) ≤ a := by
    have hx : √(8:ℝ) ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
    linarith only [ha,hx]
  linarith only [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (8:ℝ)),
    mul_le_mul_of_nonneg_left ht (by linarith only [ha] : 0 ≤ a),
    mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg U)]

end LogRank.Oriole
