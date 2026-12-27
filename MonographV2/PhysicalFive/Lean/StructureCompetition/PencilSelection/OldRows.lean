module

public import StructureCompetition.PencilSelection.OrdinaryGuard

/-!
# Three leading rows of an old readout

PAIR-OBSTRUCTION.md §3. The three rows of a correction to the
twenty are determined by its coefficient of degree twelve and the
top of the twenty-four. This statement uses the prefix itself,
without locating an octic representative via a rational inverse.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {F G w : ℝ[X]}

theorem weak_center_G (hs : StandardPair F G) (hg : G ∈ P.V*P.V) :
    G.coeff 19 = 0 := by
  have hm : P.T*P.H ∈ alignedRows 5 0 :=
    aligned_mul (i := 3) (j := 2) (by decide) (by decide) P.topBlock.1 P.octBlock.1
  have hh := aligned_mono (i := 4) (j := 5) (by decide) (weak_head_G hs hg)
  have he := (alignedRows 5 0).add_mem hh hm
  rw [sub_add_cancel] at he
  simpa only [mul_zero,zero_mul] using (aligned_iff.mp he).2

theorem weak_leading_F (hs : StandardPair F G) (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V) :
    P.T.coeff 10 = F.coeff 22/2 ∧ P.T.coeff 9 = F.coeff 21/2 := by
  have he := (weak_drops hs hf hg).1
  have ha := congrArg Prod.fst he
  have hb := congrArg (fun v : Drops => v.2.1) he
  norm_num [logDrops,logRows,head_coeff,reversed_index] at ha hb
  constructor <;> linarith

theorem old_rows (hs : StandardPair F G) (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V)
    (hw : w ∈ P.V) :
    w.coeff 11 = 0 ∧ w.coeff 10 = w.coeff 12*(F.coeff 22/2) ∧
    w.coeff 9 = w.coeff 12*(F.coeff 21/2) := by
  have hc := (aligned_iff.mp (prefix_aligned P hw)).2
  refine ⟨by simpa only [mul_zero,zero_mul] using hc,?_⟩
  obtain ⟨v,hv,c,rfl⟩ := mem_augment.mp hw
  have hd := bounded_U P _ hv
  obtain ⟨h₂,h₃⟩ := weak_leading_F hs hf hg
  have ht : P.T.coeff 12 = 1 := P.topBlock.2
  simp only [smul_eq_C_mul,coeff_add,coeff_C_mul,h₂,h₃,ht,
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 8 < 9)),
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 8 < 10)),
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 8 < 12)),
    zero_add,mul_one,and_self]

theorem weak_ratio1 (hs : StandardPair F G) (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V) :
    ratioAt F G 1 = 0 := by
  rw [hs.recur 1]
  norm_num [reversed_index,Finset.sum_range_succ,square_centered hf,weak_center_G hs hg]

end
end StructureCompetition.PencilSelection
