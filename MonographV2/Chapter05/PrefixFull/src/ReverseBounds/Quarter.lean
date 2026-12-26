module

public import ReverseBounds.TruncatedEnergy
public import ReverseBounds.Obstruction

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section


open Filter SecondTerm AlgebraicBoundary

def quarter (m : ℕ) := ⌈unitSize m / 4⌉₊

variable {m n c b r B : ℕ} {D : Finset ℕ}

lemma square_unit (m : ℕ) : unitSize m^2 = scale m := div_pow _ _ _

namespace Large

variable (h : Large m)
include h

theorem quarter_bounds :
    2 ≤ quarter m ∧ quarter m ≤ m ∧
    unitSize m ≤ 4*(quarter m:ℝ) ∧ (quarter m:ℝ) ≤ unitSize m / 4 + 1 := by
  have pos := h.u_pos
  have lo : 16 ≤ unitSize m := by
    apply le_of_mul_le_mul_right _ pos
    rw [←sq,square_unit]
    linarith [h.u_le,h.room]
  have hi := Nat.le_ceil (unitSize m/4)
  have h₂ : (2:ℝ) ≤ quarter m := by unfold quarter;linarith
  exact ⟨by exact_mod_cast h₂,Nat.ceil_le.mpr (by linarith [h.u_le]),
    by unfold quarter;linarith, (Nat.ceil_lt_add_one (by positivity)).le⟩

lemma quarter_range (hB : 0 < B) : quarter m ≤ m^2*B :=
  h.quarter_bounds.2.1.trans ((by nlinarith [h.positive] : m ≤ m^2).trans
    (Nat.le_mul_of_pos_right _ hB))

lemma quarter_axis (hB : 0 < B) :
    level (m^2*B) - level (quarter m) ≤ T m + V m + 2 + level B := by
  have hm := h.positive
  have h₁ : unitSize m ≤ (4*quarter m:ℕ) := by exact_mod_cast h.quarter_bounds.2.2.1
  have h₂ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) h.u_pos h₁
  rw [unitSize,Real.logb_div (by positivity) h.t_pos.ne'] at h₂
  change T m - V m ≤ level (4*quarter m) at h₂
  have hq := h.quarter_bounds.1
  rw [level_mul (by decide) (by omega),show (4:ℕ) = 2*2 from rfl,
    level_mul (by decide) (by decide),level_two] at h₂
  rw [level_mul (by positivity) hB,pow_two,level_mul hm hm]
  change T m+T m+level B-level (quarter m) ≤ _
  linarith only [h₂]

lemma refined (hB : 0 < B) :
    (m:ℝ)^2+5*m+1 - 2*unitSize m*((m:ℝ)-3*quarter m) +
      unitSize m^2*(level (m^2*B)-level (quarter m)) ≤
    (m:ℝ)^2-expansion m+(7/2+level B)*scale m+9*m := by
  have hT := h.t_pos
  have h₁ := mul_le_mul_of_nonneg_left h.quarter_bounds.2.2.2 h.u_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (h.quarter_axis hB) (sq_nonneg (unitSize m))
  have id : -2*unitSize m*m + unitSize m^2*(T m+V m) = -expansion m := by
    rw [unitSize,expansion]
    field_simp
    ring
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h.positive
  rw [square_unit] at h₂ id ⊢
  linarith only [h₁,h₂,id,square_unit m,hm,h.u_le]

end Large

theorem Ledger.refined (h : Ledger b D n c) (pay : r+c ≤ n^2+4*n+1)
    (hn : n ≤ m) (hm : Large m) (hB : 0 < B) :
    (r:ℝ) ≤ (m:ℝ)^2-expansion m+(7/2+level B)*scale m + 9*m +
      2*unitSize m*(n-count (m^2*B) D : ℝ) := by
  have he : (r:ℝ)+c ≤ (n:ℝ)^2+4*n+1 := by exact_mod_cast pay
  have hi : (n:ℝ) ≤ m := by exact_mod_cast hn
  have hx := mul_nonneg (sub_nonneg.mpr hi)
    (show 0 ≤ (m:ℝ)+n-2*unitSize m by linarith [Nat.cast_nonneg (α := ℝ) n,hm.u_le])
  have hy := h.sharp_dual hm.quarter_bounds.1 (hm.quarter_range hB) hm.u_pos.le
  linarith only [he,hi,hx,hy,hm.refined hB]

end
end MultiplicationBudget.ReverseBounds
