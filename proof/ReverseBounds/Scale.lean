module

public import ReverseBounds.Threshold
public import BudgetAsymptotics.Limits

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section


open Filter SecondTerm

def unitSize (m : ℕ) := (m:ℝ) / T m
def cut (m : ℕ) := ⌈unitSize m⌉₊

structure Large (m : ℕ) : Prop where
  positive : 0 < m
  log : 2 ≤ T m
  room : 8*m ≤ scale m

variable {m r n c b : ℕ} {D : Finset ℕ}

theorem large_eventually : ∀ᶠ m : ℕ in atTop, Large m := by
  filter_upwards [eventually_gt_atTop 0,T_atTop.eventually_ge_atTop 2,
    (BudgetAsymptotics.Segment.negligible_power 2).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with m hp ht h
  have pos : 0 < T m := by linarith
  have hi := (div_lt_iff₀ (show (0:ℝ)<m by positivity)).mp h
  refine ⟨hp,ht,?_⟩
  rw [scale,le_div_iff₀ (pow_pos pos 2)]
  linarith only [mul_le_mul_of_nonneg_left hi.le (Nat.cast_nonneg (α := ℝ) m)]

namespace Large
variable (h : Large m)
include h

lemma t_pos : 0 < T m := by linarith [h.log]

lemma u_pos : 0 < unitSize m := div_pos (by exact_mod_cast h.positive) h.t_pos

lemma u_le : 2*unitSize m ≤ m := by
  rw [unitSize,←mul_div_assoc,div_le_iff₀ h.t_pos,mul_comm 2]
  exact mul_le_mul_of_nonneg_left h.log (by positivity)

lemma cut_bounds : 0 < cut m ∧ cut m ≤ m ∧
    unitSize m ≤ (cut m:ℝ) ∧ (cut m:ℝ) ≤ unitSize m + 1 := by
  have hc := Nat.le_ceil (unitSize m)
  refine ⟨?_,Nat.ceil_le.mpr (by linarith [h.u_le,h.u_pos]),hc,
    (Nat.ceil_lt_add_one h.u_pos.le).le⟩
  exact_mod_cast h.u_pos.trans_le hc

lemma axis {B : ℕ} (hB : 0 < B) :
    level (m^2*B) - level (cut m) ≤ T m + V m + level B := by
  have hm := h.positive
  have h₁ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) h.u_pos h.cut_bounds.2.2.1
  rw [unitSize,Real.logb_div (by positivity) h.t_pos.ne'] at h₁
  rw [level_mul (by positivity) hB, pow_two,level_mul hm hm]
  change T m - V m ≤ level (cut m) at h₁
  change T m + T m + level B - level (cut m) ≤ _
  linarith only [h₁]

lemma range {B : ℕ} (hB : 0 < B) : cut m ≤ m^2*B :=
  h.cut_bounds.2.1.trans ((by nlinarith [h.positive] : m ≤ m^2).trans
    (Nat.le_mul_of_pos_right _ hB))

lemma window {B : ℕ} (hB : 0 < B) :
    (m:ℝ)^2 + 5*m + 1 - 2*unitSize m*((m:ℝ)-cut m) +
      unitSize m^2*(level (m^2*B)-level (cut m)+2) ≤
    (m:ℝ)^2-expansion m+(5+level B)*scale m := by
  have hT := h.t_pos
  have h₁ := mul_le_mul_of_nonneg_left h.cut_bounds.2.2.2 h.u_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (h.axis hB) (sq_nonneg (unitSize m))
  have id : -2*unitSize m*m + unitSize m^2*(T m+V m) = -expansion m := by
    rw [unitSize,expansion]
    field_simp
    ring
  have id' : unitSize m^2 = scale m := div_pow _ _ _
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h.positive
  rw [id'] at h₂ id ⊢
  linarith only [h₁,h₂,id,id',hm,h.room,h.u_le]

end Large

end
end MultiplicationBudget.ReverseBounds
