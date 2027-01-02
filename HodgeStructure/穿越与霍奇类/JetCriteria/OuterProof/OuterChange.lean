import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic

noncomputable section
namespace Outer

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def action (B : Matrix I I ℂ) (w : (J → I) → ℂ) (q : J → I) : ℂ :=
  ∑ p : J → I, (∏ j, B (q j) (p j)) * w p

omit [DecidableEq I] in
theorem compose (A B : Matrix I I ℂ) (w : (J → I) → ℂ) (q : J → I) :
    action A (action B w) q = action (A * B) w q := by
  unfold action
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro p _
  simp_rw [← mul_assoc, ← Finset.prod_mul_distrib, Matrix.mul_apply,
    Fintype.prod_sum (fun j i => A (q j) i * B i (p j)), Finset.sum_mul]

theorem fixed (w : (J → I) → ℂ) (q : J → I) :
    action 1 w q = w q := by
  unfold action
  simp_rw [Matrix.one_apply, Finset.prod_ite_zero]
  simp [← funext_iff]

theorem reverse (A B : Matrix I I ℂ) (inverse : A * B = 1)
    (w : (J → I) → ℂ) (q : J → I) :
    action A (action B w) q = w q := by
  rw [compose, inverse, fixed]

end Outer
