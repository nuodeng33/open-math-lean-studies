module

public import AQuadric.Expand

/-! A-QUADRIC-INFINITY. All five entries of the unshifted polynomial residual used by the first four equations. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

open Polynomial
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜) (x : Point 𝕜)

set_option maxHeartbeats 3500000 in
theorem coefficients (hk : d.κ ≠ 0) :
    (d.remainder x).coeff 12 = d.r12 x ∧
    (d.remainder x).coeff 11 = d.r11 x ∧
    (d.remainder x).coeff 10 = d.r10 x ∧
    (d.remainder x).coeff 9 = d.r9 x ∧
    (d.remainder x).coeff 7 = d.r7 x := by
  rw [d.cleared_eq x hk,cleared,sq (d.delta x),sq (d.difference x)]
  simp only [coeff_add,coeff_sub,coeff_C_mul]
  rw [d.delta_expand,d.difference_expand]
  simp only [mul_add,coeff_term,coeff_add,coeff_C_mul,coeff_X_pow]
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals norm_num [target,residuePart,series_get,coeff_X_pow]
  · unfold r12;ring
  · unfold r11;ring
  · unfold r10;ring
  · unfold r9;ring
  unfold r7;ring

end Input

end
end MultiplicationBudget.AQuadric
