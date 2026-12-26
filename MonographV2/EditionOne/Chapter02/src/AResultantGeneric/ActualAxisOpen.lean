module

public import AResultantGeneric.ActualPrincipal
public import AQuadricParam.AxisConditions
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! A nonzero principal polynomial in the actual 34-label rational parameter ring.
At each point of its principal open over an algebraically closed characteristic-
zero field, *all* four high-row solutions are counted, not merely the off-axis chart. -/
@[expose] public section
namespace MultiplicationBudget.AResultant.Generic
open Polynomial AQuadric AQuadricParam AQuadricResultant
noncomputable section

/-- Both axis tests are included as the extra factor of the same principal open. -/
def actualFullOpen : Parameters := actualOpen (axisGoodProduct universalPencil)

variable {K : Type*} [Field K] [CharZero K]

theorem actualFullOpen_sample [IsAlgClosed K] :
    specialize (sampleInput K) actualFullOpen ≠ 0 :=
  actual_sample_open _ specialize_sample_axisGood

theorem actualFullOpen_ne : actualFullOpen ≠ 0 := by
  intro hz
  exact (actualFullOpen_sample (K:=AlgebraicClosure ℚ)) (by rw [hz,map_zero])

theorem actualFullOpen_count [IsAlgClosed K] (d : Input K)
    (hop : specialize d actualFullOpen ≠ 0) : Nat.card {x : Point K // d.system x} = 22 := by
  obtain ⟨hG,he,hdeg,hQc,hsep⟩ := actual_principal_conditions d _ hop
  rw [map_axisGoodProduct,mapPencil_specialize] at he
  obtain ⟨hU,hW⟩ := axis_conditions_of_good _ (d.pencil_bounds hG.t) he
  have ha : d.axis ≠ 0 := mul_ne_zero hG.k hG.axis
  exact d.card_systemSolutions hG.k hG.t ha hG.smooth hQc hsep hdeg hU hW

/-- The same full-open polynomial meets every infinite-sided box of real or
complex (or any characteristic-zero field's) labels. -/
theorem actualFullOpen_meets_box (s : Label → Set K) (hs : ∀ i,(s i).Infinite) :
    ∃ d : Input K, value d ∈ Set.pi Set.univ s ∧ specialize d actualFullOpen ≠ 0 := by
  obtain ⟨z,hz,hop⟩ := rational_nonzero_on_box _ actualFullOpen_ne s hs
  refine ⟨inputOfValue z,?_,?_⟩
  · rwa [value_inputOfValue]
  · simpa [specialize,value_inputOfValue] using hop

/-- An explicit nonzero polynomial whose nonvanishing certifies exact generic
22 of the four high rows for the original Input family. -/
theorem exists_principal_open_count [IsAlgClosed K] :
    ∃ P : Parameters, P ≠ 0 ∧ specialize (sampleInput K) P ≠ 0 ∧
      ∀ d : Input K, specialize d P ≠ 0 → Nat.card {x : Point K // d.system x}=22 :=
  ⟨actualFullOpen,actualFullOpen_ne,actualFullOpen_sample,actualFullOpen_count⟩

end
end MultiplicationBudget.AResultant.Generic
