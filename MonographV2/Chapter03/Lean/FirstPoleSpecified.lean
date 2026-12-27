import FirstPeakPartition
import FirstPoleLaw

/-! Extract a normalized high chart without changing the chosen embedding of an odd place. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Semilinear Polynomial MF25.BGenericSquare StagesB BRowBridge
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

variable {K Γ : Type} [Field K] [CharZero K] [Algebra PencilField K]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
    {q : FirstPlaces} {σ : FirstEmb K}

theorem specified_away [IsAlgClosed K] (hq : retainedAway q) (hs : supports v q σ) :
    escapes v (original K σ) ∧ ¬packet v (original K σ) := by
  let := pencilAlgebra familyOne familyOne_injective
  let := pencilBaseAlgebra familyOne familyOne_injective
  constructor
  · intro fin
    exact hq.2.1 (fun j => (hs _).mp (fin j))
  intro x
  rw [packet_readout] at x
  have sm : (fun u => v (σ u)<1) =
      inMaximal PencilSource (zeroPrime (L 31)) q := by
    funext u
    exact propext ((hs.small u).trans (original_small q u))
  rw [sm] at x
  exact hq.2.2 x

theorem specified_chart [IsAlgClosed K] (hc : CenteredAtZero v)
    (i : Fintype FirstPlaces) (hq : q ∈ firstOddPoles i) (hs : supports v q σ)
    (hu : ¬Six.bounded v (highCoeffs (original K σ).val)) :
    ¬packet v (original K σ) ∧ ∃ ρ, Passage v (original K σ) ρ :=
  ⟨(specified_away ((mem_firstOddPoles i q).mp hq).1 hs).2,
   extract hc _ (physical_alternatives hc _) hu⟩

#print axioms specified_away
#print axioms specified_chart
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
