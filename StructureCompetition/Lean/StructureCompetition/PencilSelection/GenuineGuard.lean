module

public import StructureCompetition.PencilSelection.GenuineRows
public import StructureCompetition.PencilSelection.SharedPair

/-!
# A guarded pencil with zero simultaneous error

PAIR-OBSTRUCTION.md §5. The determinant equals 31/32.
Together with the shared-flag example this distinguishes the
head tests from exclusion of a whole-space Grassmann limit.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def genuineDivision := (OddRows.mk 0 0 1 2 1 1 1).divide (1/2) (1/2)

theorem genuine_parameters : alphaQ genuineRatio = 1/2 ∧ betaQ genuineRatio = 1/2 := by
  norm_num [alphaQ,betaQ,genuineRatio,initialTable_apply]

theorem genuine_residues : genuineDivision.residue = -17/512 ∧
    genuineDivision.slope (1/2) (1/2) = -31/32 := by
  norm_num [genuineDivision,OddRows.residue,OddRows.slope,HalfRows.squared,OddRows.root,OddRows.divide]

theorem genuine_mixed : mixedMinor genuineF genuineG = 31/32 := by
  rw [initial_minor genuine_standard genuine_first_rows genuine_second_rows genuine_quotient]
  dsimp only [pairedMinor]
  rw [genuine_parameters.1,genuine_parameters.2]
  change threeMinor _ _ (genuineDivision.slope (1/2) (1/2)) _ _ _ _ genuineDivision.residue = _
  rw [genuine_residues.1,genuine_residues.2]
  norm_num [threeMinor,genuineFirst,genuineSecond,genuineRatio,initialTable_apply]

theorem genuine_guards : PairGuards genuineF genuineG := by
  have hr := genuine_standard.initial genuine_first_rows genuine_second_rows genuine_quotient
  refine ⟨?_,?_,?_,?_⟩
  · rw [hr 6 (by decide)]
    norm_num [genuineRatio,initialTable_apply]
  · rw [hr 7 (by decide)]
    norm_num [genuineRatio,initialTable_apply]
  · rw [weak_chi (P := genuinePrefix) genuine_standard genuine_square.1 genuine_square.2]
    norm_num [genuinePrefix,Prefix.h,Prefix.u,Prefix.v]
  rw [genuine_mixed]
  norm_num

theorem genuine_feasible : genuinePrefix.h = 1 ∧ PairGuards genuineF genuineG ∧
    IndependentMod genuinePrefix.V genuineF genuineG ∧
    Joint24 genuineF genuineG ∧ rho24 genuineF genuineG = 0 := by
  exact ⟨by norm_num [genuinePrefix,Prefix.h,Prefix.u,Prefix.v],genuine_guards,
    genuine_standard.independent _,genuine_joint,genuine_joint.zero⟩

theorem guarded_contrast :
    PairGuards ThreeShared.A ThreeShared.G ∧ 0 < rho24 ThreeShared.A ThreeShared.G ∧
    PairGuards genuineF genuineG ∧ rho24 genuineF genuineG = 0 :=
  ⟨shared_guards,shared_pair_positive,genuine_guards,genuine_joint.zero⟩

end
end StructureCompetition.PencilSelection
