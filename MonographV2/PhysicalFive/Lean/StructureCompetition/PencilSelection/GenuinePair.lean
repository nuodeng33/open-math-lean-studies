module

public import StructureCompetition.PencilSelection.InitialRows
public import StructureCompetition.PencilSelection.PairDichotomy

/-!
# A guarded example with two genuine products

PAIR-OBSTRUCTION.md §5. A prefix with octic X⁸+X³ admits
both T² and T(T+R) as actual products. Their difference gives
the twenty in the same program. All displayed scalars are real.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def genuinePrefix : Prefix := ⟨0,0,0,0,0,1,0,0⟩

def genuineR : ℝ[X] := genuinePrefix.H+genuinePrefix.L+X^2+X
def genuineF : ℝ[X] := genuinePrefix.T^2
def genuineG : ℝ[X] := genuinePrefix.T*genuineR

theorem genuineH_eq : genuinePrefix.H = X^8+X^3 := by
  simp [genuinePrefix,Prefix.H]

theorem genuineL_eq : genuinePrefix.L = X^4 := by
  simp [genuinePrefix,Prefix.L,quartic]

theorem genuineR_mem : genuineR ∈ genuinePrefix.V := by
  apply genuinePrefix.V.add_mem _ (early_le_V _ early_X)
  apply genuinePrefix.V.add_mem _ (early_le_V _ early_X2)
  exact genuinePrefix.V.add_mem (U_le_V _ (H_mem _)) (early_le_V _ (L_mem _))

theorem genuine_square : genuineF ∈ genuinePrefix.V*genuinePrefix.V ∧
    genuineG ∈ genuinePrefix.V*genuinePrefix.V := by
  rw [genuineF,pow_two]
  exact ⟨mul_mem_mul (T_mem _) (T_mem _),mul_mem_mul (T_mem _) genuineR_mem⟩

theorem genuine_standard : StandardPair genuineF genuineG := by
  have hd : genuineR.natDegree = 8 := by
    rw [genuineR,genuineH_eq,genuineL_eq]
    compute_degree!
  have hm : genuineR.Monic := by
    rw [genuineR,add_assoc,add_assoc]
    apply (monic_H genuinePrefix).add_of_left
    apply degree_lt_degree
    rw [degree_H,genuineL_eq]
    compute_degree!
  refine ⟨(monic_T _).pow 2,?_,(monic_T _).mul hm,?_⟩
  · rw [genuineF,natDegree_pow,degree_T]
  rw [genuineG,(monic_T _).natDegree_mul hm,degree_T,hd]

theorem genuine_joint : Joint24 genuineF genuineG := by
  have ht := T_mem genuinePrefix
  have h := genuinePrefix.V.add_mem ht genuineR_mem
  have hs := ((program_V genuinePrefix).gate ht ht).gate
    (old_mem ht) (old_mem h)
  let S := augment (augment genuinePrefix.V (genuinePrefix.T*genuinePrefix.T))
    (genuinePrefix.T*(genuinePrefix.T+genuineR))
  have hf : genuineF ∈ S := by
    rw [genuineF,pow_two]
    exact old_mem (new_mem _ _)
  refine ⟨genuine_standard.deg1.le,genuine_standard.deg2.trans_le (by decide),S,hs,hf,?_⟩
  convert S.sub_mem (new_mem (augment genuinePrefix.V (genuinePrefix.T*genuinePrefix.T))
    (genuinePrefix.T*(genuinePrefix.T+genuineR))) hf using 1
  rw [genuineF,genuineG]
  ring

end
end StructureCompetition.PencilSelection
