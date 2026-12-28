module

public import StructureCompetition.SevenMarks.AxialBound

/-!
# At most seven distinct real positions on a fixed pencil

SEVEN-MARK-BOUND-CHECK.md §§1–2. One position at infinity is
included. The only guards are the nonzero prefix pivot and the
normalization W_H = 1.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

variable {y : Curve}

theorem Curve.finite_bound (h : y.valid) (hf : y.positions.Finite) :
    y.positions.ncard ≤ 7 := by
  by_cases ha : y.rA = 0
  · by_cases hb : y.rB = 0
    · by_cases hc : y.c₆ = 0
      · exact (Curve.axial_bound h ⟨ha,hb,hc⟩ hf).trans (by decide)
      exact (Curve.degree_bound h hc).2.trans (by decide)
    exact (Curve.count_test (n:=6) hb (fun _ ht => (Curve.test_roots h ht).2.1)
      (Curve.degrees h).2.1 (fun hi => (Curve.smaller h hi).2.1)).2
  exact (Curve.count_test (n:=6) ha (fun _ ht => (Curve.test_roots h ht).1)
    (Curve.degrees h).1 (fun hi => (Curve.smaller h hi).1)).2

theorem Curve.at_seven (h : y.valid) (hf : y.positions.Finite)
    (hs : 7 ≤ y.positions.ncard) :
    y.positions.ncard = 7 ∧ y.c₆ = 0 ∧ (y.rA ≠ 0 ∨ y.rB ≠ 0) := by
  have hc : y.c₆ = 0 := by
    by_contra bad
    have := (Curve.degree_bound h bad).2
    omega
  refine ⟨le_antisymm (Curve.finite_bound h hf) hs,hc,?_⟩
  by_contra! bad
  have := Curve.axial_bound h ⟨bad.1,bad.2,hc⟩ hf
  omega

end
end StructureCompetition.SevenMarks
