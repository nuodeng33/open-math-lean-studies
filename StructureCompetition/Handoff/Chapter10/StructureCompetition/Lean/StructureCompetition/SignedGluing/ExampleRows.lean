module

public import StructureCompetition.SignedGluing.ExampleExpansion

/-!
# The two leading tables and the exact formal quotient

SIGNED-GLUING.md §3 and FIVE-JOINT.md §4. Keep the lower
polynomial parameters free while recovering the Laurent quotient.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def firstTable := initialTable 2 2 1 3 1 1 (5/4) 0 (3/4) (1/2)
def secondTable := initialTable 2 2 1 3 2 0 2 0 (-3/4) (1/2)
def ratioTable := initialTable 0 0 0 0 (-1) 1 (5/4) 0 (-2) (-1/2)

set_option maxHeartbeats 700000 in
theorem upper_table : InitialRows (exampleF 0 0 0) 24 firstTable := by
  intro n hn
  have h := congrArg (fun p : ℝ[X] => p.coeff (24-n)) base_upper_expansion
  simp only [coeff_C_mul,coeff_add,coeff_sub,coeff_X_pow] at h
  interval_cases n <;> norm_num [firstTable,initialTable_apply] at h ⊢ <;> linarith only [h]

set_option maxHeartbeats 700000 in
theorem lower_table (l m : ℝ) : InitialRows (exampleG 0 0 l m) 20 secondTable := by
  intro n hn
  have h := congrArg (fun p : ℝ[X] => p.coeff (20-n)) (base_lower_expansion l m)
  simp only [coeff_C_mul,coeff_add,coeff_sub,coeff_X_pow] at h
  interval_cases n <;> norm_num [secondTable,initialTable_apply] at h ⊢ <;> linarith only [h]

theorem ratio_table : QuotientRows firstTable secondTable ratioTable := by
  intro n hn
  interval_cases n <;>
    norm_num [firstTable,secondTable,ratioTable,initialTable_apply,Finset.sum_range_succ]

end
end StructureCompetition.SignedGluing
