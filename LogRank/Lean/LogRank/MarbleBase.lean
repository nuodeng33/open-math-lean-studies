module

public import LogRank.VirgaContinuous
public import LogRank.KelvinMax

/-! A continuous clock with one change of slope. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Marble

open Real Finset Square.Fast.Brook
open scoped Classical
variable {K d h j N : ℕ} {J ρ ε δ b κ₀ κ₁ T t u : ℝ}

def φ (J t : ℝ) := 999/1000*t + 971/1000 * max (t - 106/1000*J) 0

theorem continuous (J : ℝ) : Continuous (φ J) := by unfold φ; fun_prop

theorem early (ht : t ≤ 106/1000*J) : φ J t = 999/1000*t := by
  rw [φ,max_eq_right (sub_nonpos.mpr ht),mul_zero,add_zero]

theorem late (ht : 106/1000*J ≤ t) : φ J t = 197/100*t - 102926/1000000*J := by
  rw [φ,max_eq_left (sub_nonneg.mpr ht)]
  ring

theorem zero (hJ : 0 ≤ J) : φ J 0 = 0 := by
  rw [early (by positivity),mul_zero]

theorem nonneg (J : ℝ) (ht : 0 ≤ t) : 0 ≤ φ J t := by
  unfold φ
  positivity

theorem slope (J : ℝ) (h : t ≤ u) : φ J u - φ J t ≤ 197/100 * (u-t) := by
  unfold φ
  have h₁ := le_max_left (t-106/1000*J) (0:ℝ)
  have h₂ := le_max_right (t-106/1000*J) (0:ℝ)
  rcases max_choice (u-106/1000*J) (0:ℝ) with he|he <;> rw [he] <;>
    linarith only [h,h₁,h₂]

theorem slope_early (h : t ≤ u) (hu : u ≤ 106/1000*J) :
    φ J u - φ J t = 999/1000 * (u-t) := by
  rw [early hu,early (h.trans hu),mul_sub]

theorem upper (hJ : 0 ≤ J) (ht : 0 ≤ t) : φ J t ≤ 197/100*t := by
  simpa only [zero hJ,sub_zero] using slope J ht

theorem upperSlope (J T : ℝ) : Kelvin.UpperSlope T (φ J) := by
  intro t u _ h _
  linarith only [h,slope J h]

theorem tail_decay (hT : 4*J ≤ bandTime (N+1)) (ht : t ≤ 3/2*J) :
    Iris.tail N t ≤ 8 * exp (-10*J) :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hT,ht])) (by norm_num)

theorem tail (hJ : 1 ≤ J) (hT : 4*J ≤ bandTime (N+1)) (ht : t ≤ 3/2*J) :
    Iris.tail N t ≤ 1 := by
  refine (tail_decay hT ht).trans ?_
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  linarith only [Real.add_one_le_exp (10*J),hJ]

end LogRank.Marble
