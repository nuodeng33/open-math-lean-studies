module
public import CubeResult
public import NoTies
@[expose] public section

/-! The strict version of D used in the earlier readout-dominance note
has exactly the same mass: only initial gate ties could differ. -/
open MeasureTheory Real Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {v : ℝ≥0}

def strictUnion : Set Row :=
  {q | (∀ i : Datum 4, g q.2 i < 0) ∨ q ∈ dominant ∨ q ∈ supplement}

def strictEvent (m : ℕ) : Set (Net m) := {S | ∀ j, S j ∈ strictUnion}

theorem strict_eq (hv : v ≠ 0) (m : ℕ) :
    strictEvent m =ᵐ[initial m v] classifiedEvent m := by
  filter_upwards [finite_no_ties m 4 1 (1/(512*9^3)) hv] with S h
  apply forall_congr'
  intro j
  have he : (∀ i : Datum 4, g (S j).2 i < 0) ↔ off 4 (S j).2 :=
    forall_congr' (fun i => ⟨fun h => h.le, fun hh =>
      lt_of_le_of_ne hh ((((h 0).2.2.1 i).1 j).2.2.2.2)⟩)
  change ((_ ∨ _) : Prop) ↔ ((_ ∨ _) : Prop)
  rw [he,←or_assoc]
  rfl

theorem strict_lower (hv : v ≠ 0) :
    (194796:ℝ)/1000000 ≤ (initial 2 v).real (strictEvent 2) := by
  rw [measureReal_def,measure_congr (strict_eq hv 2)]
  exact width_two_lower hv

#print axioms strict_lower
end MAIS.CoinLine.Mixed.Geometry
