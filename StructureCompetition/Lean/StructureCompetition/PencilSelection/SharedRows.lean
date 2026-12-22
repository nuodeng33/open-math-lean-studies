module

public import StructureCompetition.PencilSelection.InitialRows
public import StructureCompetition.ThreeShared.Flag

/-!
# Exact head tables of the shared-flag pencil

THREE-SHARED.md §1 and PAIR-OBSTRUCTION.md §3. Use the polynomials
of the explicit flag in the six-product obstruction. Clearing the
single scalar denominator before expanding gives integer tables.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open ThreeShared

def sharedFirst := initialTable 2 0 1 2 0 2 (-1/4) 0 (1/2) 0
def sharedSecond := initialTable 2 0 1 2 1 3 1 1 1 1
def sharedRatio := initialTable 0 0 0 0 (-1) (-1) (3/4) 1 (-1) 0

theorem shared_standard : StandardPair A G := ⟨A_monic,A_degree,G_monic,G_degree⟩

theorem shared_first_expansion : C (4:ℝ)*A =
    C 4*X^24+C 8*X^22+C 4*X^20+C 8*X^19+C 8*X^17-X^16+C 2*X^14
      -X^12-C 2*X^11-C 2*X^10-C 4*X^9-C 2*X^8-C 2*X^7-X^6
      -C 2*X^5-C 3*X^4-C 2*X^3-X^2 := by
  have he : C (4:ℝ)*A = C 4*T^2-R^2 := by
    rw [A,smul_eq_C_mul,mul_sub,← mul_assoc,← map_mul]
    norm_num
  rw [he,R,show T = H*L from rfl,H_eq,L_eq]
  norm_num [map_ofNat]
  ring

theorem shared_second_expansion : G =
    X^20+C 2*X^18+X^16+C 2*X^15+X^14+C 3*X^13+X^12+X^11+X^10+X^9+X^8+X^6 := by
  rw [G,R,show T = H*L from rfl,H_eq,L_eq]
  norm_num [map_ofNat]
  ring

theorem shared_first_rows : InitialRows A 24 sharedFirst := by
  intro n hn
  have h := congrArg (fun p : ℝ[X] => p.coeff (24-n)) shared_first_expansion
  simp only [coeff_C_mul,coeff_add,coeff_sub,coeff_X_pow] at h
  interval_cases n <;> norm_num [sharedFirst,initialTable_apply] at h ⊢ <;> linarith only [h]

theorem shared_second_rows : InitialRows G 20 sharedSecond := by
  intro n hn
  rw [shared_second_expansion]
  simp only [coeff_C_mul,coeff_add,coeff_X_pow]
  interval_cases n <;> norm_num [sharedSecond,initialTable_apply]

theorem shared_quotient : QuotientRows sharedFirst sharedSecond sharedRatio := by
  intro n hn
  interval_cases n <;>
    norm_num [sharedFirst,sharedSecond,sharedRatio,initialTable_apply,Finset.sum_range_succ]

end
end StructureCompetition.PencilSelection
