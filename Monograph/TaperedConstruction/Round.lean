module

public import TaperedConstruction.Window

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction.Geometric
open Polynomial
noncomputable section

open Filter SecondTerm
open BudgetAsymptotics
open scoped Topology

def cells (m : ℕ) := (layers m+1)*pieces m + 1
def reserve (m : ℕ) : ℝ := (m:ℝ) / T m ^ 2
def copies (m : ℕ) := ⌊((m:ℝ) - reserve m) / cells m⌋₊

def active (m : ℕ) := copies m * pieces m
def used (m : ℕ) := copies m * cells m

lemma used_eq (m : ℕ) : used m = totalCost (copies m) (layers m) (cuts m) := by
  rw [used,cells,totalCost,pieces]
  ring

lemma used_eq_active (m : ℕ) : used m = (layers m+1)*active m + copies m := by
  rw [used_eq,totalCost,active,pieces]

lemma piece_pos (m : ℕ) : 0 < pieces m := by unfold pieces; positivity

lemma cells_pos (m : ℕ) : 0 < cells m := by unfold cells; positivity

namespace Window

variable {m : ℕ} (w : Window m)

include w

lemma t_pos : 0 < T m := lt_of_lt_of_le (by norm_num) w.large

lemma t_one : 1 ≤ T m := le_trans (by norm_num) w.large

lemma level_pos : 2 ≤ layers m := by
  have h : (2:ℝ) ≤ layers m := by linarith [w.large,w.lower]
  exact_mod_cast h

lemma cells_le : (cells m:ℝ) ≤ 5 * T m ^ 5 := by
  have h := mul_le_mul w.upper w.pieces_upper (by positivity) (by have := w.t_pos; positivity)
  have h₀ := one_le_pow₀ (n := 5) w.t_one
  rw [cells];push_cast
  linarith

lemma reserve_cells : (cells m:ℝ) ≤ reserve m := by
  rw [reserve, le_div_iff₀ (pow_pos w.t_pos 2)]
  linarith only [w.surplus,pow_le_pow_right₀ w.t_one (show 7 ≤ 8 by decide),
    mul_le_mul_of_nonneg_right w.cells_le (sq_nonneg (T m)),pow_nonneg w.t_pos.le 8]

lemma reserve_large : 4 * reserve m ≤ (m:ℝ) := by
  rw [reserve,←mul_div_assoc,div_le_iff₀ (pow_pos w.t_pos 2)]
  rw [mul_comm 4]
  exact mul_le_mul_of_nonneg_left (by nlinarith [w.large]) (by positivity)

lemma used_window :
    (m:ℝ) - 2*reserve m ≤ used m ∧ (used m:ℝ) ≤ (m:ℝ)-reserve m := by
  have hc : (0:ℝ) < cells m := by exact_mod_cast cells_pos m
  have he : 0 ≤ (m:ℝ) - reserve m := by linarith [w.reserve_large,Nat.cast_nonneg (α := ℝ) m]
  have h₁ := (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg he hc.le))
  have h₂ := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (((m:ℝ)-reserve m)/cells m))
  rw [used,Nat.cast_mul,copies]
  exact ⟨by linarith only [h₂,w.reserve_cells], h₁⟩

lemma used_le : used m ≤ m := by
  have hh := w.used_window.2.trans (sub_le_self _ (show 0 ≤ reserve m by unfold reserve; positivity))
  exact_mod_cast hh

lemma copies_pos : 0 < copies m := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast w.positive
  have h : (0:ℝ) < used m := by linarith [w.used_window.1,w.reserve_large]
  exact Nat.pos_of_mul_pos_right (show 0 < used m by exact_mod_cast h)

lemma active_pos : 0 < active m := Nat.mul_pos w.copies_pos (piece_pos _)

lemma active_lower : (m:ℝ) ≤ 8*T m * active m := by
  have h₁ : (m:ℝ) ≤ 2 * used m := by linarith [w.used_window.1,w.reserve_large]
  have h₂ : (copies m:ℝ) ≤ active m := by
    exact_mod_cast Nat.le_mul_of_pos_right (copies m) (piece_pos m)
  rw [used_eq_active] at h₁
  push_cast at h₁
  have h₃ : (layers m:ℝ) + 2 ≤ 4 * T m := by linarith [w.upper,w.large]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ (show (0:ℝ) ≤ active m by positivity)]

lemma active_upper : ((layers m:ℝ) + 1) * active m ≤ m := by
  have h := w.used_le
  rw [used_eq_active] at h
  exact_mod_cast (show (layers m + 1) * active m ≤ m by omega)

end Window
end
end MultiplicationBudget.TaperedConstruction.Geometric
