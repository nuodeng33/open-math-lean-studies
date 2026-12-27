module

public import StructureCompetition.PencilSelection.FactorGraph

/-!
# Every centered twelve-peak prefix has the standard four-gate form

PAIR-OBSTRUCTION.md §§4–5. Normalize the actual octic and quartic
operands of the fourth gate separately. Their constants are old,
and removing them leaves both the generated space and its rank
unchanged.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def prefixFrom (H L : ℝ[X]) : Prefix :=
  ⟨L.coeff 2,L.coeff 1,H.coeff 6,H.coeff 5,H.coeff 4,H.coeff 3,H.coeff 2,H.coeff 1⟩

variable {H L p q : ℝ[X]} {V : Reg}

theorem prefixFrom_H (h : MonicBlock 2 H) (L : ℝ[X]) :
    (prefixFrom H L).H = H-C (H.coeff 0) := by
  have he := H.as_sum_range_C_mul_X_pow' (n := 9) (h.degree.trans_lt (by decide))
  have ht : H.coeff 8 = 1 := h.2
  have hc : H.coeff 7 = 0 := h.next
  conv_rhs => lhs; rw [he]
  simp only [prefixFrom,Prefix.H,Finset.sum_range_succ,Finset.sum_range_zero,
    ht,hc,C_0,map_one,zero_mul]
  ring

theorem prefixFrom_L (h : MonicBlock 1 L) (H : ℝ[X]) :
    (prefixFrom H L).L = L-C (L.coeff 0) := by
  have he := L.as_sum_range_C_mul_X_pow' (n := 5) (h.degree.trans_lt (by decide))
  have ht : L.coeff 4 = 1 := h.2
  have hc : L.coeff 3 = 0 := h.next
  conv_rhs => lhs; rw [he]
  simp only [prefixFrom,Prefix.L,quartic,Finset.sum_range_succ,Finset.sum_range_zero,
    ht,hc,C_0,map_one,zero_mul]
  ring

theorem prefixFrom_space (hv : Program initial 4 V) (he : early ≤ V)
    (hh : MonicBlock 2 H) (hl : MonicBlock 1 L)
    (hu : H ∈ V) (hw : L ∈ V) (ht : H*L ∈ V) :
    (prefixFrom H L).V = V := by
  have c (a : ℝ) : C a ∈ V := by simpa using mul_C_mem a (he early_one)
  have hm : (prefixFrom H L).V ≤ V := by
    apply augment_le (augment_le he _)
    · rw [Prefix.T,prefixFrom_H hh,prefixFrom_L hl]
      convert V.add_mem (V.sub_mem (V.sub_mem ht (mul_C_mem (L.coeff 0) hu))
        (mul_C_mem (H.coeff 0) hw)) (c (H.coeff 0*L.coeff 0)) using 1
      rw [map_mul]
      ring
    rw [prefixFrom_H hh]
    exact V.sub_mem hu (c _)
  have := program_finite hv
  exact Submodule.eq_of_le_of_finrank_le hm ((program_dimension hv).trans_eq (rank_V _).symm)

theorem FastFour.prefix_of_product (S : FastFour V) (hh : S.H.height = 8)
    (hz : S.slope = 0) (hp : p ∈ S.third) (hq : q ∈ S.second)
    (hd : p.natDegree = 8) (he : q.natDegree = 4) (hm : p*q ∈ V) :
    ∃ P : Prefix, P.V = V := by
  have hl := S.second_eq (S.pattern.2.2.1 hh) hz
  have hu := S.third_aligned hh hp
  rw [hz] at hu
  have hv : q ∈ alignedRows 1 0 := by rwa [aligned_one,← hl]
  have h₁ : MonicBlock 2 (monicAt 8 p) := aligned_normalize hu hd (by decide)
  have h₂ : MonicBlock 1 (monicAt 4 q) := aligned_normalize hv he (by decide)
  refine ⟨_,prefixFrom_space S.program ?_ h₁ h₂ (mul_C_mem _ (S.T.include hp))
    (mul_C_mem _ (S.T.include (S.H.include hq))) ?_⟩
  · rw [← hl]
    exact S.H.include.trans S.T.include
  convert mul_C_mem (p.coeff 8)⁻¹ (mul_C_mem (q.coeff 4)⁻¹ hm) using 1
  unfold monicAt
  ring

theorem FastFour.as_prefix (S : FastFour V) (hh : S.H.height = 8)
    (ht : S.T.height = 12) (hz : S.slope = 0) : ∃ P : Prefix, P.V = V := by
  rcases S.twelve_factors hh ht with ⟨hq,he,hd⟩|⟨hq,he,hd⟩
  · exact S.prefix_of_product hh hz S.T.right hq hd he (by rw [mul_comm]; exact S.T.self)
  exact S.prefix_of_product hh hz S.T.left hq hd he S.T.self

end
end StructureCompetition.PencilSelection
