module

public import StructureCompetition.SignedGluing.FiveCenter

/-!
# Recovering the octic modulo the early columns

FIVE-JOINT.md §1. Only three rows of the monic octic survive
a change in the first two readouts.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {P : Prefix} {g H : ℝ[X]}

theorem octic_old (hH : MonicBlock 2 H) (hg : g ∈ augment early H)
    (ht : g.coeff 8 = 1) : g-H ∈ early := by
  obtain ⟨a,ha,b,rfl⟩ := mem_augment.mp hg
  have h₈ : H.coeff 8 = 1 := hH.2
  have h₀ := coeff_eq_zero_of_natDegree_lt
    ((program_degree program_early a ha).trans_lt (by decide : 2^2 < 8))
  rw [smul_eq_C_mul,coeff_add,h₀,coeff_C_mul,h₈,mul_one,zero_add] at ht
  rwa [ht,one_smul,add_sub_cancel_right]

theorem prefix_octic (hg : g ∈ P.V) (hd : g.natDegree = 8) (ht : g.coeff 8 = 1) :
    g-P.H ∈ early := by
  apply octic_old P.octBlock _ ht
  exact (high_augment (bounded_U P) (show 8 < P.T.natDegree by rw [degree_T];decide) hg
    ).resolve_right (by rw [hd,degree_T];decide)

theorem old_octic (hg : g-P.H ∈ early) : MonicBlock 2 g ∧ g ∈ P.U := by
  have hh := early_le_U P hg
  have hm : g ∈ P.U := by simpa using P.U.add_mem hh (H_mem P)
  have he := coeff_eq_zero_of_natDegree_lt
    ((program_degree program_early _ hg).trans_lt (by decide : 2^2 < 8))
  rw [coeff_sub,show P.H.coeff 8 = 1 from P.octBlock.2] at he
  exact ⟨⟨P.head_aligned hm,sub_eq_zero.mp he⟩,hm⟩

theorem octic_rows (hg : g-P.H ∈ early) :
    g.coeff 6 = P.h6 ∧ g.coeff 5 = P.h5 ∧ g.coeff 3 = P.h3 := by
  have h := logDrops_eq (k:=1) (by decide) (show g-P.H ∈ alignedRows 1 0 by
    rwa [aligned_one])
  rw [(prefix_drops P).1] at h
  norm_num [logDrops,logRows,head_coeff,reversed_index] at h
  exact ⟨h.1,h.2.1,by rw [h.1,h.2.1] at h;linarith only [h.2.2]⟩

end
end StructureCompetition.SignedGluing
