import ExtendedReal421
import SevenColumnAll

/-! Both determinants use the same real inverse matrices. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
open MF25.Crossing44.Reconstructed MF25.RayJet Transition45 BoxCheck.Four

theorem actual_both_minors (z : Roots) (r : AtRoot z) :
    ∃ V : RealMatrices39, (∀ i, V i * chartMatrix (flatModel z i) = 1) ∧
      CrossingMatrices z (inverseFamily V) ∧
      (jetRowMatrix (inverseFamily V)).det ≠ 0 ∧ (extendedReal (inverseFamily V)).det ≠ 0 :=
  both_minors_from_rows all_local_rows r

theorem exists_both_minors :
    ∃ (z : Roots) (V : RealMatrices39), AtRoot z ∧
      (∀ i, V i * chartMatrix (flatModel z i) = 1) ∧ CrossingMatrices z (inverseFamily V) ∧
      (jetRowMatrix (inverseFamily V)).det ≠ 0 ∧ (extendedReal (inverseFamily V)).det ≠ 0 := by
  obtain ⟨z,r⟩ := root_exists
  obtain ⟨V,h⟩ := actual_both_minors z r
  exact ⟨z,V,r,h⟩

#print axioms actual_both_minors
#print axioms exists_both_minors
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
