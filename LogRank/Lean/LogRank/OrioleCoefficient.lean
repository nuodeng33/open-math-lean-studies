module

public import LogRank.Dawn

/-! Bound the cost of the variable split with an explicit additive term in the logarithm of communication. -/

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


theorem price_ratio (hn : 8 ≤ n) :
    (output n:ℝ) / √(2*(capacity n:ℝ)) = √8 * (((n:ℝ)+10)/((n:ℝ)-2)) := by
  have hn' : 8 ≤ (n:ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ)-2 := by linarith only [hn']
  unfold capacity output
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
    Nat.cast_sub (by omega)]
  norm_num only [Nat.cast_ofNat]
  have he : √(2 * (256 * ((n:ℝ) - 2)^2)) = 8*√8*((n:ℝ)-2) := by
    calc
      _ = √((8*√8*((n:ℝ)-2))^2) := by
        congr 1
        rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
        ring
      _ = _ := Real.sqrt_sq (by positivity)
  rw [he,← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -8*((n:ℝ)+10)*((n:ℝ)-2) * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8))

theorem separation {x : ℝ} (hn : 8 ≤ n) (hx : 0 ≤ x) (hl : x ≤ 2^26 * (n:ℝ)) :
    (output n:ℝ) / √(2*(capacity n:ℝ)) * x ≤ √8*x + 2^32 := by
  have h : 8 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-2 := by linarith only [h]
  have hu : √(8:ℝ) ≤ 3 := by rw [sqrt_le_iff]; norm_num
  rw [price_ratio hn,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hu hx,hl,h]

end LogRank.Oriole
