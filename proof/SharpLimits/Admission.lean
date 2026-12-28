module

public import SharpLimits.Constants

@[expose] public section
namespace MultiplicationBudget.SharpLimits
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset
noncomputable section

variable {R S a f u D x : ℕ} {p w b : ℝ}

lemma fits (h : 8 ≤ R) {z : ℝ} (hz : 0 ≤ z) (le : (R:ℝ)*z ≤ 2) :
    1 ≤ toll R*(1-z) := by
  have hr : (8:ℝ) ≤ R := by exact_mod_cast h
  have lo := mul_le_mul_of_nonneg_right hr hz
  have pr : 0 < (R:ℝ) := by linarith
  unfold toll
  field_simp
  linarith

lemma reject_base : reject false x f = 2*f+x := by simp [reject,extra];omega

lemma reject_end : reject true x f = 2*f+5*x+1 := by simp [reject,extra];omega

lemma Control.tiny (h : Control R S a f u p w) (hx : a ≤ D) (hr : R*x ≤ D)
    (hb : 0 ≤ b) (cap : (D:ℝ)*b ≤ 1) : Room false x f b (toll R) := by
  refine ⟨hb,toll_ge _,fits h.wide (by positivity) ?_⟩
  rw [←mul_assoc,←Nat.cast_mul]
  have le : R * reject false x f ≤ 2*D := by
    rw [reject_base,Nat.mul_add]
    have := h.fee
    omega
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) hb).trans
  push_cast
  linarith

lemma Control.ordinary (h : Control R S a f u p w) (hx : a ≤ D) (le : 4*x ≤ 3*D) :
    Room false x f (1/(D:ℝ)) 8 := by
  have dp := h.pos.trans_le hx
  have fee : 8*(2*f) ≤ D :=
    (Nat.mul_le_mul_right _ h.wide).trans (h.fee.trans hx)
  have bound : 8*(reject false x f:ℝ) ≤ 7*D := by
    rw [reject_base]
    exact_mod_cast (show 8*(2*f+x) ≤ 7*D by omega)
  refine ⟨by positivity,by norm_num,?_⟩
  field_simp
  linarith

lemma Control.final (h : Control R S a f u p w) (hx : a ≤ x) (le : 16*x ≤ D) :
    Room true x f (1/(D:ℝ)) 8 := by
  have fee := h.few
  have pos := h.pos
  have dp : 0 < D := by omega
  have bound : 8*(reject true x f:ℝ) ≤ 7*D := by
    rw [reject_end]
    exact_mod_cast (show 8*(2*f+5*x+1) ≤ 7*D by omega)
  refine ⟨by positivity,by norm_num,?_⟩
  field_simp
  linarith

end
end MultiplicationBudget.SharpLimits
