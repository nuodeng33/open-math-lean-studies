import SecondPoleLinkPeakDirectionNoLeading
import SecondPoleLinkPeakDirectionOdd193

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MultiplicationBudget.BReflection.GeometricMass.Peak
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 48000

theorem no_leading193 (B : Pending.Boundary) : ¬ At31 leadingPoint :=
  fun h => no_place193 B (place_of_leading h)

/-- The measured labels vanish in the original coordinates over any
odd number field. This conclusion is made before changing the b column. -/
theorem witness_zero193 (B : Pending.Boundary) {K : Type}
    [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (odd : Odd (Module.finrank ℚ K)) {y : K} {v : RowInput K}
    (h : Tenth.Witness y v) (ha : v.a=1) :
    y=0 ∧ v.b=0 ∧ v.g=0 := by
  by_contra bad
  have live : y≠0 ∨ v.b≠0 ∨ v.g≠0 := by
    by_contra! z
    exact bad z
  have pt : leadingPoint K := ⟨y,v,h,ha,live⟩
  exact no_leading193 B (locate31 K odd pt)

#print axioms no_leading193
#print axioms witness_zero193
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
