module

public import StructureCompetition.SignedGluing.ExampleRows

/-!
# All competing-history tests for the two limiting examples

SIGNED-GLUING.md §3 and FIVE-JOINT.md §4. The same nonzero
minor is obtained on both twenty readouts. Their low shifts are free.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem base_h : (examplePrefix 0).h ≠ 0 := by rw [example_h];norm_num

def baseDivision := (OddRows.mk 2 2 1 3 2 0 0).divide 0 0

theorem base_parameters : alphaQ ratioTable = 0 ∧ betaQ ratioTable = 0 := by
  norm_num [alphaQ,betaQ,ratioTable,initialTable_apply]

theorem base_division : baseDivision.residue = 0 ∧ baseDivision.slope 0 0 = -1/4 := by
  norm_num [baseDivision,OddRows.residue,OddRows.slope,HalfRows.squared,OddRows.root,OddRows.divide]

theorem base_minor (l m : ℝ) : mixedMinor (exampleF 0 0 0) (exampleG 0 0 l m) = -3/8 := by
  rw [initial_minor (example_standard base_h _ _ _ _) upper_table (lower_table l m) ratio_table]
  dsimp only [pairedMinor]
  rw [base_parameters.1,base_parameters.2]
  change threeMinor _ _ (baseDivision.slope 0 0) _ _ _ _ baseDivision.residue = _
  rw [base_division.1,base_division.2]
  norm_num [threeMinor,firstTable,secondTable,ratioTable,initialTable_apply]

theorem base_guards (l m : ℝ) : PairGuards (exampleF 0 0 0) (exampleG 0 0 l m) := by
  have h := example_weak base_h 0 0 l m
  have hr := h.standard.initial upper_table (lower_table l m) ratio_table
  refine ⟨?_,?_,?_,?_⟩
  · rw [hr 6 (by decide)]
    norm_num [ratioTable,initialTable_apply]
  · rw [hr 7 (by decide)]
    norm_num [ratioTable,initialTable_apply]
  · rw [weak_chi h.standard h.first h.second,example_h]
    norm_num [examplePrefix]
  rw [base_minor]
  norm_num

end
end StructureCompetition.SignedGluing
