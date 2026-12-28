module

public import StructureCompetition.PencilSelection.FiveNormal

/-!
# The monic centered first-factor section

PENCIL-SELECTION.md §4. Every source parameter gives a monic centered
first member, including parameters where the residue vanishes. Restore
the other two degrees of freedom by translation and rescaling.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection

def firstMap (z : SeedVector) := firstRows (seedF z)

theorem seed_first_monic (z : SeedVector) : centered24 (seedF z) := by
  have hg : (seedG z).natDegree = 20 :=
    (weakLower_degree (seedPrefix z) (slot 15 z) (seedLow_le 16 z) (seedLow_le 23 z)).2
  obtain ⟨ha,hd⟩ := seedA_monic z
  obtain ⟨hm,he⟩ := shifted_leading ha hd hg (seedV_mem 31 z) (slot 30 z)
  refine ⟨hm,he,?_⟩
  have h₁ : seedA z ∈ alignedRows 6 0 :=
    aligned_square (i := 3) (by decide) (prefix_aligned (seedPrefix z))
      (mul_mem_mul (twelve_input _ (seedU_mem 7 z)).1 (twelve_input _ (seedU_mem 11 z)).1)
  have h₂ : (seedA z).coeff 23 = 0 := by
    simpa only [mul_zero,zero_mul] using (aligned_iff.mp h₁).2
  rw [seedF,coeff_add,coeff_add,coeff_C_mul,h₂,coeff_eq_zero_of_natDegree_lt
    (hg.trans_lt (by decide : 20 < 23)),coeff_eq_zero_of_natDegree_lt
    ((bounded_V _ _ (seedV_mem 31 z)).trans_lt (by decide : 12 < 23)),mul_zero,add_zero,add_zero]

theorem normalized_five (p : ℝ[X]) (hd : p.natDegree = 24) :
    centered24 (taylor (shiftFive (fiveRows p)) (monicAt 24 p)) := by
  obtain ⟨hm,he⟩ := monicAt_row hd (by decide)
  have ht : (monicAt 24 p).coeff 24 = 1 := by simpa only [he] using hm.coeff_natDegree
  refine ⟨(leadingCoeff_taylor ..).trans hm,(natDegree_taylor ..).trans he,?_⟩
  rw [translated_row he.le,show 24-23+1=2 from rfl,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,Nat.choose_self,
    show 1+23=24 from rfl,Nat.choose_succ_self_right 23,ht,monicAt,coeff_C_mul]
  change _ + _ * _ * (-(p.coeff 24)⁻¹*p.coeff 23/24)^1 = _
  push_cast
  ring

theorem restore_five {x : FiveVector} (hx : x 24 ≠ 0) {q : ℝ[X]}
    (hq : centered24 q) (he : normalFive x = firstRows q) :
    x = changeFive (x 24) (-shiftFive x) (fiveRows q) := by
  obtain ⟨p,hd,rfl⟩ := five_rows_surjective x
  change p.coeff 24 ≠ 0 at hx
  have hp := natDegree_eq_of_le_of_coeff_ne_zero hd hx
  rw [normalFive_rows hd] at he
  rw [changeFive_rows _ _ hq.2.1.le,← (normalized_five p hp).ext hq he,taylor_mul,taylor_C,
    taylor_taylor,neg_add_cancel,taylor_zero,monicAt]
  change _ = fiveRows (C (p.coeff 24)*(C (p.coeff 24)⁻¹*p))
  rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hx,map_one,one_mul]

theorem firstMap_poly : PMap firstMap := by
  refine polynomial_array fun i => ?_
  exact ((show seedGood jetSeed from jetSeed_ok).first.row i.val).poly

theorem first_five_poly : PMap (fun z => fiveRows (seedF z)) := by
  refine polynomial_array fun i => ?_
  exact ((show seedGood jetSeed from jetSeed_ok).first.row i.val).poly

end
end StructureCompetition.PencilSelection
