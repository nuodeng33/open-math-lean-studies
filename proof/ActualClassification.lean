module
public import Ch6Upper.LocalClassification
public import PrefixEightBound

@[expose] public section

/-! The last window in Section 6.5, using the full eight-product
prefix obstruction. The gap decisions themselves remain open. -/
namespace MF25.LocalConvexity.Circuits
open MultiplicationBudget AlgebraicBoundary
open Ch6Upper

theorem boundary_eight_actual : D 8 = 56 := by
  refine le_antisymm PrefixFreedom.D_eight_le56 ((D_greatest 8).2 ?_)
  exact Spectra.HasOpen.noIdentity
    ((TypicalCost.interior_E_nonempty_iff_ambient 8 56).mp CubicLine.interior_E_8_56_nonempty)

theorem eight_covered_and_excluded : Eight :=
  ⟨covered_55, window_iff_bound.mpr ((d_le_D 8).trans PrefixFreedom.D_eight_le56)⟩

theorem actual_inputs : Inputs Gap d :=
  inputs_iff.mpr ⟨seven_checked, eight_covered_and_excluded⟩

theorem actual_indicator (m r : ℕ) : TypicalCost.gapBit m r = bit (Gap m r) := by
  classical
  unfold TypicalCost.gapBit bit
  exact if_congr Iff.rfl rfl rfl

theorem actual_boundaries : D 5 = 20 ∧ D 6 = 32 ∧ D 7 = 44 ∧ D 8 = 56 :=
  ⟨OneHole.D_five, D_six, SevenFlag.D_seven_eq44_actual, boundary_eight_actual⟩

theorem actual_degrees :
    d 5 = 20 ∧ d 6 = 32 - 2 * bit (Gap 6 32) ∧ d 7 = 44 - 2 * bit (Gap 7 44) ∧
    d 8 = 56 - bit (Gap 8 56) :=
  degrees actual_inputs

theorem second_actual :
    (2 * d 7 ≤ d 6 + d 8 ↔ 4 * bit (Gap 7 44) ≥ 2 * bit (Gap 6 32) + bit (Gap 8 56)) ∧
    (2 * d 7 ≤ d 6 + d 8 ↔ (Gap 6 32 ∨ Gap 8 56 → Gap 7 44)) :=
  second_iff actual_inputs

theorem simultaneous_actual :
    (2 * d 6 ≤ d 5 + d 7 ∧ 2 * d 7 ≤ d 6 + d 8) ↔
    bit (Gap 6 32) = bit (Gap 7 44) ∧ bit (Gap 7 44) ≥ bit (Gap 8 56) :=
  simultaneous_iff actual_inputs

theorem triples_actual :
    (2 * d 6 ≤ d 5 + d 7 ∧ 2 * d 7 ≤ d 6 + d 8) ↔
    (d 6, d 7, d 8) = (32, 44, 56) ∨ (d 6, d 7, d 8) = (30, 42, 56) ∨
      (d 6, d 7, d 8) = (30, 42, 55) :=
  triples_iff actual_inputs

theorem density_windows :
    (d 6 = 30 ∨ d 6 = 32) ∧ (d 7 = 42 ∨ d 7 = 44) ∧ (d 8 = 55 ∨ d 8 = 56) := by
  obtain ⟨-,h6,h7,h8⟩ := actual_degrees
  rcases bit_spec (Gap 6 32) with a|a <;>
    rcases bit_spec (Gap 7 44) with b|b <;>
    rcases bit_spec (Gap 8 56) with c|c <;> omega

#print axioms boundary_eight_actual
#print axioms eight_covered_and_excluded
#print axioms actual_inputs
#print axioms actual_indicator
#print axioms actual_boundaries
#print axioms actual_degrees
#print axioms first_actual
#print axioms second_actual
#print axioms simultaneous_actual
#print axioms triples_actual
#print axioms density_windows

end MF25.LocalConvexity.Circuits
