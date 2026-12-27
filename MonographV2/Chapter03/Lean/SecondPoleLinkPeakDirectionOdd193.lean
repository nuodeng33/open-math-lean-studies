import SecondPoleLinkPeakDirection193
import SecondPoleLinkPeakDirectionExclude
import SecondPoleLinkPeakDirectionRoot
import FirstPeakOddPlace31

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (evalTerms)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 58000

/-- The integer form of the eleven equations, with the measured
coordinates still in the order of the original direction. -/
def activeIntegral (K : Type) [Field K] [CharZero K] : Prop :=
  ∃ x : Fin 11→K, (x 7≠0 ∨ x 8≠0 ∨ x 9≠0) ∧ ∀ j, evalTerms (polys j) x=0

theorem no_place193 (B : Pending.Boundary) : ¬ Place :=
  no_place B axis193

theorem no_active193 (B : Pending.Boundary) : ¬ At31 activeIntegral := by
  intro h
  cases h with
  | intro L _ v _ _ _ _ hc h3 h6 hd p =>
    obtain ⟨x,l,e⟩ := p
    exact no_place193 B (normalize_main v x l e hc h3 h6 hd)

/-- System 193 is used on the affine chart. The only certificate argument
left here is the collection of boundary charts. -/
theorem odd_coordinates193 (B : Pending.Boundary) {K : Type}
    [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (odd : Odd (Module.finrank ℚ K)) (x : ℕ→K)
    (h : ∀ i, evalR 42 x (equations i)=0) : x 7=0 ∧ x 8=0 ∧ x 9=0 := by
  by_contra z
  have l : x 7≠0 ∨ x 8≠0 ∨ x 9≠0 := by
    by_contra! e
    exact z e
  exact no_active193 B (locate31 K odd ⟨fun i=>x i.val,l,integral_eq x h⟩)

#print axioms activeIntegral
#print axioms no_place193
#print axioms no_active193
#print axioms odd_coordinates193
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
