module

public import CutRanks.Main
public import Mathlib.Data.EReal.Basic

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open Filter AlgebraicBoundary ReverseBounds

/-- Extended reals avoid any hypothesis that the rescaled deficits
remain bounded above. -/
def relativeLoss (a : ℕ → ℕ) (m : ℕ) : EReal :=
  ↑(((m:ℝ)^2-a m)/((m:ℝ)*Real.sqrt m))

theorem liminf_loss (a : ℕ → ℕ) (ha : ∀ m, a m ≤ D m) :
    (constant:EReal) ≤ liminf (relativeLoss a) atTop := by
  apply (le_liminf_iff).mpr
  intro x hx
  obtain ⟨c,xc,cc⟩ := EReal.exists_between_coe_real hx
  filter_upwards [boundaries (EReal.coe_lt_coe_iff.mp cc),eventually_gt_atTop 0] with m h hm
  apply xc.trans
  apply EReal.coe_lt_coe_iff.mpr
  rw [lt_div_iff₀ (by positivity)]
  have le : (a m:ℝ) ≤ D m := by exact_mod_cast ha m
  linarith only [h.1,le]

theorem real_liminf : (constant:EReal) ≤ liminf (relativeLoss d) atTop :=
  liminf_loss d d_le_D

theorem algebraic_liminf : (constant:EReal) ≤ liminf (relativeLoss D) atTop :=
  liminf_loss D (fun _ => le_rfl)

theorem multicut_liminf :
    ((Real.sqrt 2/3:ℝ):EReal) ≤ liminf (relativeLoss d) atTop := by
  apply le_trans _ real_liminf
  rw [EReal.coe_le_coe_iff,constant]
  apply Real.le_sqrt (by positivity) (by norm_num) |>.mpr
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem pivot_gaps_liminf :
    ((1/Real.sqrt 12:ℝ):EReal) ≤ liminf (relativeLoss d) atTop := by
  apply le_trans _ real_liminf
  rw [EReal.coe_le_coe_iff,constant]
  apply Real.le_sqrt (by positivity) (by norm_num) |>.mpr
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

end
end MultiplicationBudget.CutRanks
