module

public import StructureCompetition.PencilSelection.GenuinePair

/-!
# The exact finite row certificate of the feasible example

PAIR-OBSTRUCTION.md §5. This calculation includes the unconstrained
constant term of the polynomial part of the quotient, which is −1.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def genuineFirst := initialTable 0 0 0 2 0 0 0 0 1 0
def genuineSecond := initialTable 0 0 1 2 1 1 0 1 1 1
def genuineRatio := initialTable 0 0 (-1) 0 (-1) (-1) 1 1 2 3

theorem genuine_first_expansion : genuineF = X^24+C 2*X^19+X^14 := by
  rw [genuineF,Prefix.T,genuineH_eq,genuineL_eq]
  norm_num [map_ofNat]
  ring

theorem genuine_second_expansion : genuineG =
    X^20+X^16+C 2*X^15+X^14+X^13+X^11+X^10+X^9+X^8 := by
  rw [genuineG,genuineR,Prefix.T,genuineH_eq,genuineL_eq]
  norm_num [map_ofNat]
  ring

theorem genuine_first_rows : InitialRows genuineF 24 genuineFirst := by
  intro n hn
  rw [genuine_first_expansion]
  simp only [coeff_C_mul,coeff_add,coeff_X_pow]
  interval_cases n <;> norm_num [genuineFirst,initialTable_apply]

theorem genuine_second_rows : InitialRows genuineG 20 genuineSecond := by
  intro n hn
  rw [genuine_second_expansion]
  simp only [coeff_C_mul,coeff_add,coeff_X_pow]
  interval_cases n <;> norm_num [genuineSecond,initialTable_apply]

theorem genuine_quotient : QuotientRows genuineFirst genuineSecond genuineRatio := by
  intro n hn
  interval_cases n <;>
    norm_num [genuineFirst,genuineSecond,genuineRatio,initialTable_apply,Finset.sum_range_succ]

end
end StructureCompetition.PencilSelection
