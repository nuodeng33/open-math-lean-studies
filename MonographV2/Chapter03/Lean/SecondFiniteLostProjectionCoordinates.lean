import SecondFiniteLostProjection

namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]
set_option maxHeartbeats 1000000

/-- All original chart direction slots on the full-label lift agree with
the physical normalized coordinates using the masked target labels. -/
theorem secondChartLift_coordinates (A B:Bool) (y:Fin 31→E) (u:Fin 10→E) (xp up:E):
    let z:=secondChartLift A B y u xp up
    z 0=u 0-algebraMap ℚ E (3/8)*secondLabelMask A B y 30 ∧
    z 1=u 1-algebraMap ℚ E (3/8)*secondLabelMask A B y 29 ∧
    z 2=u 3 ∧ z 3=u 4 ∧ z 4=xp ∧ z 6=up ∧ z 8=u 7 ∧ z 9=u 8 ∧ z 20=3*u 9:=by
  have eq (i : ℕ) (hi : ∀ a b, secondChartCut a b i = false) :
      secondChartLift A B y u xp up i =
      biChartAssignment (secondLabelMask A B y) u xp up i := by
    have h := congrFun (secondChartLift_mask_assignment A B y u xp up) i
    simpa only [secondChartMask, hi A B, Bool.false_eq_true, ite_false] using h
  exact ⟨eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide),
    eq 4 (by decide), eq 6 (by decide), eq 8 (by decide), eq 9 (by decide), eq 20 (by decide)⟩

#print axioms secondChartLift_coordinates
end
end MultiplicationBudget.BReflection.Semilinear
