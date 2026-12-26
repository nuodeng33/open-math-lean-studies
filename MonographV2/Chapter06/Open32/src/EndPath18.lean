import FullPath18
import GuardPath18
import EightGatePrograms
open MF25.DoubleOrbit.Chart Filter Set Polynomial StructureCompetition.PencilSelection
open scoped Topology
namespace MF25.ChapterSix.OpenRanks.Path18
noncomputable section
/-- The near-witness coefficient image consists entirely of the actual original
8-gate chart outputs at parameters for which every recorded pivot and the final
output have precisely their prescribed degrees. No special zero row or degenerate
lower-budget realization is being counted as a witness for this history. -/
theorem guarded_physical_open :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U,
      ∃ z : E, valid z ∧ coords 57 (HistoryJets.Path18.output (param z)) = y ∧
        ∃ V, Program initial 8 V ∧ HistoryJets.Path18.output (param z) ∈ V := by
  obtain ⟨U,hU,ho,hcenter⟩ := mem_nhds_iff.mp (true_coefficients_open valid_near)
  refine ⟨U,ho,⟨_,hcenter⟩,?_⟩
  intro y hy
  obtain ⟨z,hz,eq⟩ := hU hy
  exact ⟨z,hz,eq,HistoryJets.Path18.eight_gate_program _⟩
#print axioms guarded_physical_open
end
end MF25.ChapterSix.OpenRanks.Path18
