module

public import StructureCompetition.PencilSelection.SharedRows

/-!
# All four exact tests of the three-shared flag

THREE-SHARED.md §1. The determinant test applies to the shared
flag with no genericity assumption. Its exact value is negative.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open ThreeShared

def sharedDivision := (OddRows.mk 2 0 1 2 1 3 1).divide (1/2) (1/2)

theorem shared_parameters : alphaQ sharedRatio = 1/2 ∧ betaQ sharedRatio = 1/2 := by
  norm_num [alphaQ,betaQ,sharedRatio,initialTable_apply]

theorem shared_residues : sharedDivision.residue = -125/512 ∧
    sharedDivision.slope (1/2) (1/2) = -19/32 := by
  norm_num [sharedDivision,OddRows.residue,OddRows.slope,HalfRows.squared,OddRows.root,OddRows.divide]

theorem shared_mixed : mixedMinor A G = -87/512 := by
  rw [initial_minor shared_standard shared_first_rows shared_second_rows shared_quotient]
  dsimp only [pairedMinor]
  rw [shared_parameters.1,shared_parameters.2]
  change threeMinor _ _ (sharedDivision.slope (1/2) (1/2)) _ _ _ _ sharedDivision.residue = _
  rw [shared_residues.1,shared_residues.2]
  norm_num [threeMinor,sharedFirst,sharedSecond,sharedRatio,initialTable_apply]

theorem shared_guards : PairGuards A G := by
  have hr := shared_standard.initial shared_first_rows shared_second_rows shared_quotient
  refine ⟨?_,?_,?_,?_⟩
  · rw [hr 6 (by decide)]
    norm_num [sharedRatio,initialTable_apply]
  · rw [hr 7 (by decide)]
    norm_num [sharedRatio,initialTable_apply]
  · rw [weak_chi (P := ThreeShared.P) shared_standard A_square G_square,ThreeShared.residual]
    norm_num [ThreeShared.P]
  rw [shared_mixed]
  norm_num

end
end StructureCompetition.PencilSelection
