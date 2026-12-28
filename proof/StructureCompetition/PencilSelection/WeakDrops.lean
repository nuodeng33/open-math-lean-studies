module

public import StructureCompetition.PencilSelection.DirectGuard

/-!
# Weak logarithmic triples and the explicit quartic obstruction

PAIR-OBSTRUCTION.md §§2 and 5. Compute the three drops directly
on the polynomial product space. In particular the second guard
is invariant under arbitrary old shifts.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {F G f g : ℝ[X]}

theorem Prefix.octBlock (P : Prefix) : MonicBlock 2 P.H :=
  ⟨octic_aligned P,show P.H.coeff 8 = 1 from (degree_H P) ▸ (monic_H P).coeff_natDegree⟩

theorem Prefix.lowBlock (P : Prefix) : MonicBlock 1 P.L :=
  ⟨quartic_aligned P,show P.L.coeff 4 = 1 from (degree_L P) ▸ (monic_L P).coeff_natDegree⟩

theorem Prefix.topBlock (P : Prefix) : MonicBlock 3 P.T :=
  ⟨prefix_aligned P (T_mem P),show P.T.coeff 12 = 1 from (degree_T P) ▸ (monic_T P).coeff_natDegree⟩

theorem Prefix.head_aligned (P : Prefix) : P.U ≤ alignedRows 2 0 :=
  augment_le (aligned_lower (program_degree program_early) (by decide)) P.octBlock.1

theorem weak_head_F (hs : StandardPair F G) (hf : F ∈ P.V*P.V) :
    F-P.T*P.T ∈ alignedRows 5 0 := by
  obtain ⟨A,hA,B,hB,he⟩ := head_24 P hf hs.first hs.deg1
  have ha := aligned_mul (i := 3) (j := 2) (by decide) (by decide)
    P.topBlock.1 (P.head_aligned hA)
  have hb := aligned_square (i := 2) (by decide) P.head_aligned hB
  rw [← he,pow_two,add_assoc,add_sub_cancel_left]
  exact (alignedRows 5 0).add_mem ha (aligned_mono (i := 4) (j := 5) (by decide) hb)

theorem weak_head_G (hs : StandardPair F G) (hg : G ∈ P.V*P.V) :
    G-P.T*P.H ∈ alignedRows 4 0 := by
  obtain ⟨A,hA,B,hB,he⟩ := head_below_24 P hg (hs.deg2.trans_lt (by decide))
  obtain ⟨u,hu,c,rfl⟩ := mem_augment.mp hA
  have hm := aligned_mul (i := 3) (j := 1) (by decide) (by decide)
    P.topBlock.1 (show u ∈ alignedRows 1 0 by rwa [aligned_one])
  have hn := aligned_square (i := 2) (by decide) P.head_aligned hB
  have ht := (alignedRows 4 0).add_mem hm hn
  have h₁ : G-C c*(P.T*P.H) ∈ alignedRows 4 0 := by
    rw [← he,smul_eq_C_mul]
    convert ht using 1
    ring
  have hz := aligned_remainder h₁ (Or.inr (by decide : 16 < 20))
  rw [coeff_sub,coeff_C_mul,hs.topG,show 20=12+8 from rfl,
    coeff_mul_add_eq_of_natDegree_le (degree_T P).le (degree_H P).le,
    P.topBlock.2,P.octBlock.2,one_mul,mul_one] at hz
  rw [(sub_eq_zero.mp hz).symm,map_one,one_mul] at h₁
  exact h₁

theorem weak_drops (hs : StandardPair F G) (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V) :
    logDrops 24 F = logDrops 12 P.T + logDrops 12 P.T ∧
      logDrops 20 G = logDrops 12 P.T + logDrops 8 P.H ∧
      logDrops 12 P.T = logDrops 8 P.H + logDrops 4 P.L := by
  have ha := logDrops_eq (k := 5) (by decide) (weak_head_F hs hf)
  have hb := logDrops_eq (k := 4) (by decide) (weak_head_G hs hg)
  exact ⟨ha.trans (logDrops_mul (i := 3) (j := 3) (by decide) (by decide) P.topBlock P.topBlock),
    hb.trans (logDrops_mul (i := 3) (j := 2) (by decide) (by decide) P.topBlock P.octBlock),
    logDrops_mul (i := 2) (j := 1) (by decide) (by decide) P.octBlock P.lowBlock⟩

theorem prefix_drops (P : Prefix) :
    logDrops 8 P.H = (P.h6,P.h5,P.h3-P.h6*P.h5) ∧
    logDrops 4 P.L = (P.d,P.e,-P.d*P.e) := by
  simp only [logDrops,logRows,head_coeff,Prefix.H,Prefix.L,quartic,
    coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,reversed_index]
  norm_num [neg_mul]

theorem weak_chi (hs : StandardPair F G) (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V) :
    chi F G = 2*(2*P.h3+P.h-P.h6*P.h5)/9 := by
  obtain ⟨hf',hg',ht⟩ := weak_drops hs hf hg
  rw [chi,hf',hg',ht,(prefix_drops P).1,(prefix_drops P).2]
  simp only [quarticCheck,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prefix.h,Prefix.u,Prefix.v]
  ring

end
end StructureCompetition.PencilSelection
