module

public import StructureCompetition.PencilSelection.ParallelEscape
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# An analytic branch at an affine limiting equation

PENCIL-SELECTION.md §3. Treat the position parameter and the
projective shift as a joint two-dimensional parameter.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff

theorem analytic_crossing {f : Pair × ℝ → ℝ} {x : Pair} {y m c : ℝ}
    (h : ContDiffAt ℝ ω f (x,y)) (hm : m ≠ 0)
    (ha : ∀ b, f (x,b) = m*b+c) (hz : m*y+c = 0) :
    ∃ u : Pair → ℝ, u x = y ∧ ContDiffAt ℝ ω u x ∧
      ∀ᶠ z in 𝓝 x, f (z,u z) = 0 ∧ ContDiffAt ℝ ω u z := by
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hv : (fderiv ℝ f (x,y) ∘L ContinuousLinearMap.inr ℝ Pair ℝ).IsInvertible := by
    have hd := (h.differentiableAt hn).hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
    have he : f ∘ (fun b : ℝ => (x,b)) = fun b => m*b+c := funext ha
    rw [he] at hd
    have hp := ((hasFDerivAt_id (𝕜 := ℝ) y).const_mul m).add_const c
    refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ m hm).toContinuousLinearEquiv,?_⟩
    rw [hd.unique hp]
    rfl
  have hd := h.contDiffAt_implicitFunction hn hv
  refine ⟨_,h.implicitFunction_apply_self hn hv,hd,?_⟩
  filter_upwards [h.eventually_apply_implicitFunction hn hv,hd.eventually (by simp)] with z h₁ h₂
  exact ⟨h₁.trans ((ha y).trans hz),h₂⟩

end
end StructureCompetition.PencilSelection
