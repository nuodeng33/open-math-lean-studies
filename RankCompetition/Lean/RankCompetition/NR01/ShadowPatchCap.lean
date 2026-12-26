module

public import RankCompetition.NR01.ShadowPatchCount

/-!
# A bound on blocks using only their own vertices
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

variable {r d : ℕ} {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}

variable {U : Finset (Fin r)}

theorem determined_by (M : Picture n W b) (v : Points W b)
    {s : Fin r} (hs : s ∈ U) (he : active v.val = U.erase s)
    (z : Fin r → ℝ) (hz : z ∈ M.space) (h : ∀ i ∈ U, z i = 0) : z = 0 := by
  have heq : z = M.mass z • v.val := by
    apply sub_eq_zero.mp
    refine v.property.2 _ ((M.dir _).mpr ⟨M.space.sub_mem hz
      (M.space.smul_mem _ (M.mem _)), ?_⟩) ?_
    · simp [M.norm]
    intro i hi
    have hmem : i ∈ U := (mem_erase.mp (he ▸ hi)).2
    simp [h i hmem,mem_active.mp hi]
  have hv : v.val s ≠ 0 := fun e => notMem_erase _ _
    (show s ∈ U.erase s by rw [← he];exact mem_active.mpr e)
  have hh : M.mass z * v.val s = 0 := (congrFun heq s).symm.trans (h s hs)
  simpa [(mul_eq_zero.mp hh).resolve_right hv] using heq

theorem small_omissions (M : Picture n W b) (h : Escape W b d)
    (hu : U.card = d+1) {L : Finset (Fin r)} (hl : L ⊆ U)
    (hv : ∀ i ∈ L, ∃ v : Points W b, active v.val = U.erase i) : L.card ≤ 5 := by
  by_contra! hle
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < L.card)
  obtain ⟨x,hx⟩ := hv _ hi
  let T := U \ L
  have ht : T.card + 6 ≤ d+1 := by
    rw [show T = U \ L from rfl,card_sdiff_of_subset hl,hu]
    have := card_le_card hl
    omega
  obtain ⟨j,hj,z,hz⟩ := h U T hu sdiff_subset ht
  have pts (k : Fin r) : ∃ v : Points W b, k ∈ L → active v.val = U.erase k := by
    by_cases hk : k ∈ L
    · obtain ⟨v,hv'⟩ := hv k hk
      exact ⟨v,fun _ => hv'⟩
    exact ⟨x,fun h' => (hk h').elim⟩
  choose v hv' using pts
  have pos (k : Fin r) (hk : k ∈ L) : 0 < (v k).val k := by
    refine ((v k).property.1.2 k).lt_of_ne ?_
    intro eq
    have he := mem_active.mpr eq.symm
    rw [hv' k hk] at he
    exact notMem_erase _ _ he
  have coord (k : Fin r) (hk : k ∈ L) (l : Fin r) (hl' : l ∈ U) (hne : l ≠ k) :
      (v k).val l = 0 := mem_active.mp (by rw [hv' _ hk];exact mem_erase.mpr ⟨hne,hl'⟩)
  have ht0 (k : Fin r) (hk : k ∈ T) : z.val k = 0 := mem_active.mp (hz (mem_insert_of_mem hk))
  have heq : z.val = ∑ k ∈ L, (z.val k / (v k).val k) • (v k).val := by
    apply sub_eq_zero.mp
    refine determined_by M x (hl hi) hx _ (M.space.sub_mem (M.mem z)
      (M.space.sum_mem fun _ _ => M.space.smul_mem _ (M.mem _))) ?_
    intro l hl'
    rw [Pi.sub_apply, Finset.sum_apply]
    by_cases hL : l ∈ L
    · rw [sum_eq_single_of_mem l hL]
      · simp [(pos l hL).ne']
      intro k hk ne
      simp [coord k hk l hl' ne.symm]
    rw [ht0 l (mem_sdiff.mpr ⟨hl',hL⟩),sum_eq_zero,sub_zero]
    intro k hk
    simp [coord k hk l hl' (fun eq => hL (eq.symm ▸ hk))]
  have ex : ∃ k ∈ L, 0 < z.val k := by
    by_contra! hzero
    have he : z.val = 0 := by
      apply determined_by M x (hl hi) hx _ (M.mem z)
      intro k hk
      by_cases hk' : k ∈ L
      · exact le_antisymm (hzero k hk') (z.property.1.2 k)
      exact ht0 k (mem_sdiff.mpr ⟨hk,hk'⟩)
    have hm := M.norm z
    rw [he,map_zero] at hm
    exact zero_ne_one hm
  have pj (k : Fin r) (hk : k ∈ L) : 0 < (v k).val j := by
    refine ((v k).property.1.2 j).lt_of_ne ?_
    intro he
    have e := mem_active.mpr he.symm
    rw [hv' _ hk] at e
    exact hj (mem_erase.mp e).2
  have eq := congrFun heq j
  rw [Finset.sum_apply,mem_active.mp (hz (mem_insert_self _ _))] at eq
  apply eq.not_lt
  apply sum_pos'
  · intro k hk
    exact mul_nonneg (div_nonneg (z.property.1.2 k) (pos k hk).le) (pj k hk).le
  obtain ⟨k,hk,hp⟩ := ex
  exact ⟨k,hk,mul_pos (div_pos hp (pos k hk)) (pj k hk)⟩

theorem patch_cap [NeZero n] (F : Perimeter n r d)
    (M : Picture n W b) (h : Escape W b d) (hf : ∀ i, Vertex W b (F.H i))
    (hu : U.card = d+1) : (F.block U).card ≤ 5 := by
  let L := U.filter fun s => ∃ x : Points W b, active x.val = U.erase s
  have hsub : (F.block U).image F.A ⊆ L.image U.erase := by
    intro T ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨s,h₁,_,h₂⟩ := F.missing hu hi
    exact mem_image.mpr ⟨s,mem_filter.mpr ⟨h₁,⟨F.H i,hf i⟩,h₂⟩,h₂.symm⟩
  have hl := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injective _ F.A_inj] at hl
  exact hl.trans (small_omissions M h hu (filter_subset _ _) fun _ hs => (mem_filter.mp hs).2)

end RankCompetition.NR01.Odd.Cubic
