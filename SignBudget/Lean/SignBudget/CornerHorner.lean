module

public import SignBudget.CornerExpansion

@[expose] public section
set_option autoImplicit false
open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Four.Corner

/-- Simultaneous absolute and Lipschitz bounds on [-2,2]. -/
structure Bound (f : ℝ → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  size : ∀ x, |x| ≤ 2 → |f x| ≤ M
  lip : ∀ x y, |x| ≤ 2 → |y| ≤ 2 → |f x - f y| ≤ M * |x-y|

namespace Bound

variable {f : ℝ → ℝ} {M M' : ℝ}

theorem const (c : ℝ) : Bound (fun _ => c) |c| :=
  ⟨abs_nonneg _,fun _ _ => le_rfl,fun x y _ _ => by
    rw [sub_self,abs_zero]
    positivity⟩

theorem times (h : Bound f M) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    |x*f x-y*f y| ≤ 3*M*|x-y| := by
  rw [show x*f x-y*f y = x*(f x-f y)+(x-y)*f y by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul hx (h.lip x y hx hy) (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left (h.size y hy) (abs_nonneg (x-y))
  linarith

theorem step {c : ℝ} (h : Bound f M) :
    Bound (fun x => c + x*f x) (|c|+3*M) := by
  have hM := h.nonneg
  refine ⟨by positivity,?_,?_⟩
  · intro x hx
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have := mul_le_mul hx (h.size x hx) (abs_nonneg _) (by norm_num)
    linarith
  · intro x y hx hy
    rw [add_sub_add_left_eq_sub]
    exact (h.times hx hy).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (abs_nonneg c)) (abs_nonneg _))

theorem relax (h : Bound f M) (hg : M ≤ M') : Bound f M' :=
  ⟨h.nonneg.trans hg,fun x hx => (h.size x hx).trans hg,
    fun x y hx hy => (h.lip x y hx hy).trans (mul_le_mul_of_nonneg_right hg (abs_nonneg _))⟩

end Bound

theorem H0_bound : Bound H0 0.002 := by
  unfold H0
  refine Bound.relax (Bound.step (Bound.step (Bound.step (Bound.step (Bound.step (Bound.step (Bound.step (Bound.step (Bound.const _))))))))) ?_
  norm_num

theorem H1_bound : Bound H1 0.00001 := by
  unfold H1
  refine Bound.relax (Bound.step (Bound.step (Bound.step (Bound.step (Bound.step (Bound.step (Bound.const _))))))) ?_
  norm_num

theorem H2_bound : Bound H2 0.000000000002 := by
  unfold H2
  refine Bound.relax (Bound.step (Bound.step (Bound.step (Bound.step (Bound.const _))))) ?_
  norm_num

theorem H3_bound : Bound H3 0.00000000000000000002 := by
  unfold H3
  refine Bound.relax (Bound.step (Bound.const _)) ?_
  norm_num

end SignBudget.Four.Corner
