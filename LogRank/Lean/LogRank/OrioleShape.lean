module

public import LogRank.OrioleCoefficient

/-! Retain the lower order log correction when rounding the real bound. -/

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


open Refine.All
variable {J : ℝ}

theorem shape_le (hj : 2 ≤ J) : shape J ≤ 129+log J := by
  have hp : 0 < J := by linarith only [hj]
  have hh : 1 ≤ 1+log J := le_add_of_nonneg_right (log_nonneg (by linarith only [hj]))
  rw [shape,log_div hp.ne' (zero_lt_one.trans_le hh).ne']
  linarith only [log_nonneg hh]

theorem shape_slack (hj : 2 ≤ J) :
    √(shape J) ≤ √(log J) + 12 := by
  have he := log_nonneg (show 1 ≤ J by linarith only [hj])
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  nlinarith only [shape_le hj,sq_sqrt he,Real.sqrt_nonneg (log J)]

theorem ratio_small (hn : 8 ≤ n) :
    (output n:ℝ) / √(2*(capacity n:ℝ)) ≤ 9 := by
  have h : 8 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-2 := by linarith only [h]
  have hu : √(8:ℝ) ≤ 3 := by rw [sqrt_le_iff]; norm_num
  rw [price_ratio hn,← mul_div_assoc,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ n+10 by positivity),h]

theorem large_scale (hn : 8 ≤ n) (hj : 2 ≤ J) (hl : √(log J) ≤ 2^26 * (n:ℝ)) :
    (output n:ℝ) / √(2*(capacity n:ℝ)) * √(J*shape J) ≤
      √8 * √(J*log J) + (2^32+108)*√J := by
  have hp : 0 ≤ J := by linarith only [hj]
  rw [Real.sqrt_mul hp,Real.sqrt_mul hp,← mul_assoc,mul_right_comm _ (√J),
    ← mul_assoc, mul_right_comm (√8),← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left (shape_slack hj) (by positivity))
  linarith only [separation hn (Real.sqrt_nonneg _) hl,ratio_small hn]

end LogRank.Oriole
