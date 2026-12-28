module
public import Spectra.Locus
public import Ch6Upper.TypicalCostSummary
public import Connections.LocalConvexityBridge

@[expose] public section

/-! Section 6.5 for the full program image in the exact-degree locus. -/
namespace MF25.LocalConvexity.Circuits
open MultiplicationBudget AlgebraicBoundary

theorem seven_checked : Seven :=
  ⟨Spectra.Universal.dense Ch6Upper.Seven42.universal_seven_42,
   (gap_iff 7 43).mpr SevenFlag.denseAt_seven_43_false,
   fun r h _ => (gap_iff 7 r).mpr (SevenFlag.denseAt_seven_above44_false h)⟩

theorem covered_55 : DenseAt 8 55 := Spectra.Universal.dense Ch6Upper.Eight55.universal_eight_55

theorem inputs_iff_window :
    Inputs Gap d ↔ ∀ r, 56 < r → r ≤ 61 → Gap 8 r := by
  rw [inputs_iff]
  exact ⟨fun h => h.2.window8, fun w => ⟨seven_checked, covered_55, w⟩⟩

theorem window_iff_bound :
    (∀ r, 56 < r → r ≤ 61 → Gap 8 r) ↔ d 8 ≤ 56 := by
  constructor
  · intro win
    exact Nat.le_of_not_gt fun h => (maximum 8).1 (upper8_of_window win _ h)
  · intro bound r hr _
    by_contra h
    exact not_le_of_gt hr (((maximum 8).2 r h).trans bound)

theorem actual_degrees_through_seven :
    d 5 = 20 ∧ d 6 = 32 - 2 * bit (Gap 6 32) ∧ d 7 = 44 - 2 * bit (Gap 7 44) :=
  ⟨OneHole.d_five, degree_six, degree_seven seven_checked⟩

theorem first_actual :
    (2 * d 6 ≤ d 5 + d 7 ↔ 2 * bit (Gap 6 32) ≥ bit (Gap 7 44)) ∧
    (2 * d 6 ≤ d 5 + d 7 ↔ (Gap 7 44 → Gap 6 32)) :=
  first_of_seven seven_checked

theorem classification_of_real_upper (bound : d 8 ≤ 56) :
    (d 8 = 56 - bit (Gap 8 56)) ∧
    (2 * d 7 ≤ d 6 + d 8 ↔ 4 * bit (Gap 7 44) ≥ 2 * bit (Gap 6 32) + bit (Gap 8 56)) ∧
    (2 * d 7 ≤ d 6 + d 8 ↔ (Gap 6 32 ∨ Gap 8 56 → Gap 7 44)) ∧
    ((2 * d 6 ≤ d 5 + d 7 ∧ 2 * d 7 ≤ d 6 + d 8) ↔
       bit (Gap 6 32) = bit (Gap 7 44) ∧ bit (Gap 7 44) ≥ bit (Gap 8 56)) ∧
    ((2 * d 6 ≤ d 5 + d 7 ∧ 2 * d 7 ≤ d 6 + d 8) ↔
       (d 6, d 7, d 8) = (32, 44, 56) ∨ (d 6, d 7, d 8) = (30, 42, 56) ∨
       (d 6, d 7, d 8) = (30, 42, 55)) := by
  have h := inputs_iff.mp (inputs_iff_window.mpr (window_iff_bound.mpr bound))
  exact ⟨degree_eight h.2, (second_of_remaining h).1, (second_of_remaining h).2,
    simultaneous_of_remaining h, triples_of_remaining h⟩

#print axioms seven_checked
#print axioms covered_55
#print axioms inputs_iff_window
#print axioms window_iff_bound
#print axioms actual_degrees_through_seven
#print axioms first_actual
#print axioms classification_of_real_upper
end MF25.LocalConvexity.Circuits
