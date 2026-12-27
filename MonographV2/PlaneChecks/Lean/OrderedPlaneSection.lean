import Ch4.Filling
import Ch4.RelativeSection

/-! Consequences of the ordered count for the actual union of real planes.

These implications apply to the same ordered degree used in the pencil calculation.
The choice of a perpendicular vector depends on the plane.
-/
namespace MultiplicationBudget.DropUnion

set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

theorem generic_B_even_of_degree (h : Even OrderedB.N) {p : E32}
    (hp : p ∈ GenericPlaneTargets) : Even (Nat.card (BPlanesThrough p)) := by
  obtain ⟨_, _, _, _, _, he⟩ := generic_physical_B_count hp
  exact Nat.even_iff.mpr (he.trans (Nat.even_iff.mp h))

theorem empty_zeros_of_degree (h : Even OrderedB.N) :
    ∃ p : Point33, 0 < p (Fin.last 32) ∧ AlgebraicIndependent ℚ p ∧
      p ∉ closure (outputCone actualFrontierUnion) ∧ prescribedZeros p ∅ := by
  obtain ⟨p, F, hp, hi, ho, _, _, keep, _⟩ := relative_section_reduction
  refine ⟨p, hp, hi, ho, keep ∅ (Finset.empty_subset F) ?_⟩
  simp [Nat.even_iff.mp h]

theorem nonvanishing_section_of_degree (h : Even OrderedB.N) :
    ∃ w : FlatActualUnionPoint → E32, Continuous w ∧
      (∀ R, matVec33 R.val (w R) = 0) ∧
      (∀ R, R.val ∈ Gr8Pi31 → w R = e32) ∧
      ∀ R, w R ≠ 0 := by
  obtain ⟨_, _, _, _, _, w, hc, hp, hd, hz, _⟩ := empty_zeros_of_degree h
  exact ⟨w, hc, hp, hd, fun R h0 => Finset.notMem_empty R ((hz R).mp h0)⟩

#print axioms generic_B_even_of_degree
#print axioms empty_zeros_of_degree
#print axioms nonvanishing_section_of_degree
end MultiplicationBudget.DropUnion
