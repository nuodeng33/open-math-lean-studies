import FirstPeakMass31
import FirstPeakOcticMidExit

/-! Every retained odd first place gives one of the two actual
odd-degree tests at 31. Excluding both suffices for the physical mass. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Semilinear
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 42000

theorem high_alternatives : HighAlternatives := by
  intro K _ _ _ _ A q σ ρ hc hs hr ho h hn
  exact Octic.Mid.alternatives hc hs hr ho h hn

theorem odd_pole31 (i : Fintype FirstPlaces) {q : FirstPlaces} (hq : q ∈ firstOddPoles i) :
    At31 tiedPoint ∨ At31 leadingPoint :=
  pole_of_high high_alternatives i hq

theorem first_even (ht : ¬At31 tiedPoint) (hl : ¬At31 leadingPoint) :
    ∀ i, Even (I₁ i) := by
  intro i
  apply even_of_no_odd
  exact fun _ hq => (odd_pole31 i hq).elim ht hl

#print axioms high_alternatives
#print axioms odd_pole31
#print axioms first_even
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
