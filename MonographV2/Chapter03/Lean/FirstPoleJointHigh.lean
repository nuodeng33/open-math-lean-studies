import FirstPoleSpecified
import FirstPoleHorizontalResultMap

/-! A single embedding and a single physical scale for each retained odd place.
The horizontal exclusion removes the bounded alternative at the chosen odd place. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 45000

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K] [IsAlgClosed K]
    {A : ValuationSubring K} {q : FirstPlaces}

theorem odd_high (hc : CenteredAtZero A.valuation) (i : Fintype FirstPlaces)
    (hq : q ∈ firstOddPoles i) :
    ∃ σ : FirstEmb K, supports A.valuation q σ ∧
      escapes A.valuation (original K σ) ∧ ¬packet A.valuation (original K σ) ∧
      ∃ ρ, Passage A.valuation (original K σ) ρ := by
  obtain ⟨σ,hs,he,_,_,hu⟩ := Quartic.Horizontal.unbounded hc i hq
  obtain ⟨hn,hρ⟩ := specified_chart hc i hq hs hu
  exact ⟨σ,hs,he,hn,hρ⟩

#print axioms odd_high
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
