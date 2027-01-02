module

public import LogRank.AdjoinPlusRoot

/-! Pointwise clock comparison including one upward rounding step. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AdjoinPlus

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev

theorem clock_bounds {x y c : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ c*x) (hc : 0 ≤ c) :
    (x/(1+x))^2 ≤ y^2/(1+y^2) ∧ y^2/(1+y^2) ≤ 2*c*(x/(1+x)) := by
  have h₀ := hx.trans hxy
  have h₁ : x/(1+x) ≤ y/(1+y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hxy]
  have h₂ : y/(1+y) ≤ c*(x/(1+x)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul hy (by gcongr) (by positivity) (by positivity)
  constructor
  · refine (pow_le_pow_left₀ (by positivity) h₁ 2).trans ?_
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by nlinarith)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ zero_le_two)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hb : 0 ≤ y^2-y+2 := by nlinarith [sq_nonneg (y-1/2)]
  linarith only [mul_nonneg h₀ hb]

theorem clock_times {s n t : ℝ} (ht : 0 ≤ t) (hs : s ≤ n) (hn : n ≤ s+1) :
    let x := exp (2*s)*t
    let y := exp (2*n)*t
    (x/(1+x))^2 ≤ y^2/(1+y^2) ∧ y^2/(1+y^2) ≤ 2*exp 2*(x/(1+x)) := by
  refine clock_bounds (by positivity) (by gcongr) ?_ (exp_pos _).le
  rw [← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [hn])) ht

end LogRank.AdjoinPlus
