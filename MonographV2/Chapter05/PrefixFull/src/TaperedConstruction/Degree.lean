module

public import TaperedConstruction.Budget

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction.Geometric
open Polynomial
noncomputable section

open Filter SecondTerm
open BudgetAsymptotics
open scoped Topology

namespace Window
variable {m : ℕ} (w : Window m)
include w

lemma level_large : 0 < (layers m:ℝ)+1 := by
  have := w.level_pos
  positivity

lemma lead_positive : 0 < T m + V m := add_pos_of_pos_of_nonneg w.t_pos w.log_nonneg

lemma used_square :
    (m:ℝ)^2 - (used m:ℝ)^2 ≤ 4*scale m := by
  have h₀ : (used m:ℝ) ≤ m := by exact_mod_cast w.used_le
  have h₁ : (m:ℝ) - used m ≤ 2*reserve m := by linarith [w.used_window.1]
  calc
    _ = ((m:ℝ)-used m) * ((m:ℝ)+used m) := by ring
    _ ≤ 2*reserve m * (2*m) :=
      mul_le_mul h₁ (by linarith) (by positivity) (by unfold reserve; positivity)
    _ = 4*scale m := by unfold scale reserve; ring

lemma active_square : (active m:ℝ)^2 ≤ 4*scale m := by
  have h₁ := mul_le_mul_of_nonneg_right w.lower (Nat.cast_nonneg (α := ℝ) (active m))
  have h₂ := (le_div_iff₀ w.t_pos).mpr
    (show (active m:ℝ) * T m ≤ 2 * m by
      linarith [w.active_upper,Nat.cast_nonneg (α := ℝ) (active m)])
  exact (pow_le_pow_left₀ (by positivity) h₂ 2).trans_eq (by unfold scale;ring)

lemma active_product : (m:ℝ) * active m ≤ leading m + 40*scale m := by
  let b := (layers m:ℝ)+1
  let c := T m + V m
  have hb : 0 < b := w.level_large
  have hc : 0 < c := w.lead_positive
  have h₁ : (active m:ℝ) ≤ (m:ℝ) / b := (le_div_iff₀ hb).mpr
    (by rw [mul_comm];exact w.active_upper)
  have h₂ : T m ^ 2 ≤ 2 * (b*c) := by
    have hh := mul_le_mul (show T m / 2 ≤ b by unfold b;linarith [w.lower])
      (show T m ≤ c by unfold c;linarith [w.log_nonneg]) w.t_pos.le hb.le
    linarith
  have ht := w.t_pos
  have h₃ : c-b ≤ 20 := by unfold b c;linarith [w.floor]
  calc
    _ ≤ (m:ℝ) * ((m:ℝ)/b) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = leading m + (m:ℝ)^2 * (c-b)/(b*c) := by
      change _ = (m:ℝ)^2/c + _
      field_simp
      ring
    _ ≤ leading m + (m:ℝ)^2*20/(b*c) := by
      exact add_le_add_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₃ (by positivity)) (by positivity)) _
    _ ≤ leading m + 40*scale m := by
      apply add_le_add_right
      rw [scale,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (m:ℝ))]

theorem degree_bound : (m:ℝ)^2 - w.geometry.target ≤ leading m + 48*scale m := by
  have h := w.geometry.target_bounds.1
  rw [←used_eq] at h
  have h₁ : (used m:ℝ)^2 ≤ (w.geometry.target:ℝ) + used m * (active m:ℝ) + (active m:ℝ)^2 := by
    exact_mod_cast h
  have h₂ : (used m:ℝ) ≤ m := by exact_mod_cast w.used_le
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) (active m))
  linarith only [h₁,h₃,w.used_square,w.active_square,w.active_product]

end Window
end
end MultiplicationBudget.TaperedConstruction.Geometric
