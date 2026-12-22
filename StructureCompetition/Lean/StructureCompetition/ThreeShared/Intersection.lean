module

public import StructureCompetition.ThreeShared.Mismatch

/-! The squared fifth space meets every target exactly in W, even when the target includes high degrees. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

lemma remove_top {p : ℝ[X]} {k : ℕ} (hp : p ∈ tower k) (hs : p ∈ fifth*fifth) :
    p ∈ tower 2 := by
  have hh : p ∈ tower 3 :=
    truncate hp ((fifth_square_bound _ hs).trans_lt (by decide))
  obtain ⟨v,hv,a,rfl⟩ := mem_augment.mp hh
  by_cases ha : a = 0
  · simpa only [ha,zero_smul,add_zero] using hv
  have hd : (a • (extra 2 - A^2)).natDegree = 46 := by
    rw [natDegree_smul_of_smul_regular _ (IsSMulRegular.of_ne_zero ha),mismatch_48]
  have h : A ∈ fifth := new_mem _ _
  have sub : v + a • (extra 2 - A^2) ∈ fifth*fifth := by
    rw [smul_sub,← add_sub_assoc,pow_two]
    exact (fifth*fifth).sub_mem hs ((fifth*fifth).smul_mem a (mul_mem_mul h h))
  have hl : v.natDegree ≤ 40 := tower_bound 2 _ hv
  have he : (v + a • (extra 2 - A^2)).natDegree = 46 :=
    (natDegree_add_eq_right_of_natDegree_lt (hl.trans_lt (by omega))).trans hd
  have := fifth_gap sub (by omega)
  omega

theorem fifth_intersection (k : ℕ) : tower k ⊓ (fifth*fifth) = W := by
  refine le_antisymm ?_ (le_inf (base_le k) W_in_square)
  rintro p ⟨hp,hs⟩
  have h2 := remove_top hp hs
  have hm : p.natDegree ≤ 40 := tower_bound 2 _ h2
  have h1 : p ∈ tower 1 := truncate h2 ((fifth_gap hs (by omega)).trans_lt (by decide))
  obtain ⟨w,hw,b,rfl⟩ := mem_augment.mp h1
  by_cases hb : b=0
  · simpa only [hb,zero_smul,add_zero] using! hw
  have h := (fifth*fifth).sub_mem hs (W_in_square hw)
  rw [add_sub_cancel_left] at h
  exact (first_excluded (by
    simpa only [inv_smul_smul₀ hb] using (fifth*fifth).smul_mem b⁻¹ h)).elim

theorem fourth_intersection (k : ℕ) : tower k ⊓ (V*V) = W :=
  le_antisymm ((inf_le_inf_left _ square_inclusion).trans (fifth_intersection k).le)
    (le_inf (base_le k) old_square)

theorem fifth_directions {U : Reg} {k : ℕ} (h : U ≤ tower k) (hs : U ≤ fifth*fifth) :
    U ≤ W := (le_inf h hs).trans (fifth_intersection k).le

end

end StructureCompetition.ThreeShared
