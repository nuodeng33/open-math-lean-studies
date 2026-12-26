module

public import TaperedConstruction.Round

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

lemma geo_tail : layers m ^ 2 ≤ 2^cuts m := by
  have h₁ : (layers m:ℝ)^2 ≤ 4 * T m ^ 2 := by
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (layers m))
      (show (layers m:ℝ) ≤ 2*T m by linarith [w.upper]) 2]
  have h₂ : 64 ≤ T m ^ 2 := by nlinarith [w.large]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (T m))
  have h₄ : (layers m:ℝ)^2 ≤ (pieces m:ℝ) := by linarith only [h₁,h₃,w.pieces_lower]
  exact_mod_cast h₄

lemma geo_small : 2^cuts m * (layers m+1)^2 ≤ 2^layers m := by
  have h₁ := mul_le_mul w.pieces_upper
    (pow_le_pow_left₀ (show (0:ℝ) ≤ layers m+1 by positivity) w.upper 2)
    (by positivity) (by positivity)
  have h₂ := w.surplus.trans (le_mul_of_one_le_right (by positivity) w.t_one)
  have h₃ : (pieces m:ℝ) * ((layers m:ℝ) + 1)^2 ≤ (2:ℝ)^layers m := by
    linarith only [h₁,h₂,w.second,pow_le_pow_right₀ w.t_one (show 6 ≤ 8 by decide),
      pow_nonneg w.t_pos.le 8]
  exact_mod_cast h₃

lemma geo_large : 512*2^layers m ≤ (copies m*2^cuts m) * layers m ^ 2 := by
  have h₁ := w.first.trans (mul_le_mul_of_nonneg_right w.active_lower w.t_pos.le)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_pos w.t_pos two_pos).le w.lower 2) (show (0:ℝ) ≤ active m by positivity)
  have h₃ : 512 * (2:ℝ)^layers m ≤ (active m:ℝ) * (layers m:ℝ)^2 := by
    linarith only [h₁,h₂,pow_pos (two_pos : (0:ℝ) < 2) (layers m)]
  exact_mod_cast h₃

theorem geometry : Geometry (copies m) (layers m) (cuts m) :=
  ⟨w.copies_pos,w.depth,w.geo_small,w.geo_large,w.geo_tail⟩

lemma poly_overhead : 1000*(layers m:ℝ)^2 * (pieces m:ℝ) ≤ reserve m / 2 := by
  have h₁ := mul_le_mul
    (pow_le_pow_left₀ (show (0:ℝ) ≤ layers m by positivity)
      (show (layers m:ℝ) ≤ 2 * T m by linarith [w.upper]) 2)
    w.pieces_upper (by positivity) (by positivity)
  rw [reserve,le_div_iff₀ (by norm_num),le_div_iff₀ (pow_pos w.t_pos 2)]
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (T m)),w.surplus,
    pow_nonneg w.t_pos.le 8]

lemma short_overhead :
    (layers m:ℝ) * copies m + top (layers m) (cuts m) ≤ reserve m / 2 := by
  have h₁ : (layers m:ℝ) * copies m * pieces m ≤ (m:ℝ) := by
    have hx : ((layers m:ℝ) + 1) * ((copies m:ℝ) * pieces m) ≤ m := by
      rw [← Nat.cast_mul];exact w.active_upper
    linarith only [hx,show (0:ℝ) ≤ (copies m:ℝ) * pieces m by positivity]
  have h₂ : (top (layers m) (cuts m):ℝ) * pieces m ≤ m * T m := by
    rw [←Nat.cast_mul,pieces,w.geometry.top_mul]
    push_cast
    linarith only [w.first,pow_pos (two_pos : (0:ℝ) < 2) (layers m)]
  have h₃ : 32*(1+T m) ≤ T m^2 := by nlinarith [w.large]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) m)
  rw [reserve,le_div_iff₀ (by norm_num),le_div_iff₀ (pow_pos w.t_pos 2)]
  apply (mul_le_mul_iff_left₀ (pow_pos w.t_pos 2)).mp
  have h₅ := mul_le_mul_of_nonneg_left w.pieces_lower
    (show (0:ℝ) ≤ (layers m:ℝ) * copies m + top (layers m) (cuts m) by positivity)
  linarith only [h₁,h₂,h₄,h₅]

theorem budget : capCost (copies m) (layers m) (cuts m) ≤ m := by
  rw [capCost,←used_eq]
  have h₁ := w.poly_overhead
  have h₂ := w.short_overhead
  have h₃ : (used m:ℝ) + layers m * (copies m:ℝ) + top (layers m) (cuts m) +
      1000 * (layers m:ℝ) ^ 2 * pieces m ≤ m := by
    linarith only [h₁,h₂,w.used_window.2]
  exact_mod_cast h₃

theorem through : Circuit.Through m w.geometry.target :=
  w.geometry.exact w.level_pos w.budget_bits (bits_bound w.positive) w.budget

end Window
end
end MultiplicationBudget.TaperedConstruction.Geometric
