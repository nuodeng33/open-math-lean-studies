module

public import TR03.HardMeasure
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Constants for the union over all coordinate sets. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open MeasureTheory
variable {j k p : ℕ}

theorem two_power (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  rw [← mul_one (n : ℝ),Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num) he n

theorem cost_bound (w : Window j k p) :
    (2 : ℝ) ^ j * Real.exp (-32*(p:ℝ)^2) + Real.exp (-4*(p:ℝ)^2) ≤
      Real.exp (-3*(k:ℝ)) := by
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast w.size
  have hk : (k:ℝ) ≤ (p:ℝ)^2 := by exact_mod_cast w.cover
  have hj : (j:ℝ) ≤ k := by exact_mod_cast w.short
  have ha : (2:ℝ)^j * Real.exp (-32*(p:ℝ)^2) ≤ Real.exp (-4*(k:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right (two_power j) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hk,hj,h1])
  have hb : Real.exp (-4*(p:ℝ)^2) ≤ Real.exp (-4*(k:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith only [hk])
  refine (add_le_add ha hb).trans ?_
  rw [← two_mul]
  have he : (2:ℝ) ≤ Real.exp k := le_trans (by linarith only [h1]) (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,show (k:ℝ) + -4*k = -3*k by ring]

theorem affordable (hk : 0 < k) :
    (2:ℝ)^(2*k) * Real.exp (-3*k) < 1 := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (two_power _) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,Real.exp_lt_one_iff]
  push_cast
  linarith only [show 0 < (k:ℝ) by exact_mod_cast hk]

end TR03.Hard
