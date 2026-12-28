module

public import Ch2Signed3Final
public import Ch2Signed4Final

@[expose] public section

namespace MultiplicationBudget.Ch2SignedEndToEnd

open MultiplicationBudget.AQuadric

/-- Combined end-to-end theorem for both original rational samples from Chapter 2 §2.3–2.4
    (a-quadric-infinity.md §4, PDF pp. 41–45):
    - Sample 1 (Δ = 140499): 6 distinct real stationary points, Hessian sign sum = -4,
      sgn(u)-weighted Hessian sign sum = 0, and 22 distinct complex solutions.
    - Sample 2 (Δ = -11228): 2 distinct real stationary points, Hessian sign sum = -2,
      sgn(u)-weighted Hessian sign sum = 0, and 22 distinct complex solutions. -/
theorem ch2_both_original_rational_samples :
    ((Ch2Signed3.inp ℝ).disc = (140499 : ℝ) ∧
      Nat.card Ch2Signed3.statSet = 6 ∧
      (∑ i : Fin 6, ARealIndexLocal.hessianSign (Ch2Signed3.inp ℝ) (Ch2Signed3.exactPoints i).val) = (-4 : ℤ) ∧
      (∑ i : Fin 6, ARealIndexLocal.hessianSign (Ch2Signed3.inp ℝ) (Ch2Signed3.exactPoints i).val *
        (if 0 < (Ch2Signed3.exactPoints i).val.1 then (1 : ℤ) else -1)) = 0 ∧
      Nat.card {x : Point ℂ // (Ch2Signed3.inp ℂ).system x} = 22) ∧
    ((Ch2Signed4.inp ℝ).disc = (-11228 : ℝ) ∧
      Nat.card Ch2Signed4.statSet = 2 ∧
      (∑ i : Fin 2, ARealIndexLocal.hessianSign (Ch2Signed4.inp ℝ) (Ch2Signed4.exactPoints i).val) = (-2 : ℤ) ∧
      (∑ i : Fin 2, ARealIndexLocal.hessianSign (Ch2Signed4.inp ℝ) (Ch2Signed4.exactPoints i).val *
        (if 0 < (Ch2Signed4.exactPoints i).val.1 then (1 : ℤ) else -1)) = 0 ∧
      Nat.card {x : Point ℂ // (Ch2Signed4.inp ℂ).system x} = 22) := by
  have h3 := Ch2Signed3.signed_table
  have h4 := Ch2Signed4.signed_table
  exact ⟨⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, Ch2Signed3.complex_count_C⟩,
         ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, Ch2Signed4.complex_count_C⟩⟩

end MultiplicationBudget.Ch2SignedEndToEnd
