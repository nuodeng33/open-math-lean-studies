module

public import RankCompetition.NR01.ShadowPerimeterCount

/-!
# Bounding the number of vertices in an interval by active sets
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

def Escape (W : Submodule ℝ (Fin r → ℝ)) (b : Fin r → ℝ) (d : ℕ) : Prop :=
  ∀ U T : Finset (Fin r), U.card = d+1 → T ⊆ U → T.card + 6 ≤ d+1 →
    ∃ j ∉ U, ∃ x : Points W b, insert j T ⊆ active x.val

theorem escape_six (hr : 8 ≤ r) (h : PairCover W b) : Escape W b 6 := by
  intro U T hu _ ht
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card (s := U)
    (t := univ) (by rw [card_univ,Fintype.card_fin];omega)
  exact ⟨j,hj,h (insert j T) ((card_insert_le _ _).trans (by omega))⟩

theorem cap_packet (h : Escape W b d) (hd : finrank ℝ W = d)
    (M : Picture n W b) (P : Packet W b) : P.L.card ≤ 5 := by
  by_contra! hle
  have contained (j : Fin r) (z : Points W b) (hz : insert j P.T ⊆ active z.val) :
      j ∈ active z.val ∧ P.T ⊆ active z.val :=
    ⟨hz (mem_insert_self _ _),(subset_insert _ _).trans hz⟩
  let : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  have ht : P.T.card+6 ≤ d+1 := by
    rw [Packet.T,card_sdiff_of_subset P.subset,P.big,hd]
    have := card_le_card P.subset
    rw [P.big,hd] at this
    omega
  obtain ⟨j,hj,z,hz⟩ := h P.U P.T (P.big.trans (by rw [hd])) sdiff_subset ht
  have hzj := mem_active.mp (contained j z hz).1
  have hzt : ∀ k ∈ P.T, z.val k = 0 := fun _ hk => mem_active.mp ((contained j z hz).2 hk)
  have hex : ∃ i ∈ P.L, 0 < z.val i := by
    by_contra! hall
    have hzero : z.val = 0 := by
      apply P.determined M (M.mem z)
      intro i hi
      by_cases hil : i ∈ P.L
      · exact le_antisymm (hall i hil) (z.property.1.2 i)
      · exact hzt i (mem_sdiff.mpr ⟨hi,hil⟩)
    have hm := M.norm z
    rw [hzero, map_zero] at hm
    exact zero_ne_one hm
  have pos (i : Fin r) (hi : i ∈ P.L) : 0 < (P.v i).val j := by
    refine ((P.v i).property.1.2 j).lt_of_ne ?_
    intro e
    have h' := mem_active.mpr e.symm
    rw [P.act i hi] at h'
    exact hj (mem_erase.mp h').2
  have e := congrFun (P.reconstruct M (M.mem z) hzt) j
  rw [Finset.sum_apply, hzj] at e
  apply e.not_lt
  apply sum_pos'
  · intro i hi
    exact mul_nonneg (div_nonneg (z.property.1.2 i) (P.v_pos hi).le) (pos i hi).le
  · obtain ⟨i, hi, hp⟩ := hex
    exact ⟨i, hi, mul_pos (div_pos hp (P.v_pos hi)) (pos i hi)⟩

theorem packet_of_block [NeZero n] (F : Perimeter n r d)
    (hd : finrank ℝ W = d) (hs : ∀ x : Points W b, BasisSet W (active x.val))
    (hf : ∀ i, Vertex W b (F.H i)) {U : Finset (Fin r)}
    (hu : U.card = d+1) (h : 6 ≤ (F.block U).card) :
    ∃ P : Packet W b, 6 ≤ P.L.card := by
  let : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  let L := U.filter fun s => ∃ x : Points W b, active x.val = U.erase s
  have hsub : (F.block U).image F.A ⊆ L.image U.erase := by
    intro T ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨s,h₁,_,h₂⟩ := F.missing hu hi
    have he : F.A i = U.erase s := by
      rw [h₂]
      ext k
      simp
    exact mem_image.mpr ⟨s,mem_filter.mpr ⟨h₁,⟨F.H i,hf i⟩,he⟩,he.symm⟩
  have hl := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injective _ F.A_inj] at hl
  have hc : 6 ≤ L.card := h.trans hl
  have pts (i : Fin r) : ∃ v : Points W b, i ∈ L → active v.val = U.erase i := by
    by_cases hi : i ∈ L
    · obtain ⟨v,hv⟩ := (mem_filter.mp hi).2
      exact ⟨v,fun _ => hv⟩
    exact ⟨⟨_,hf 0⟩,fun h => (hi h).elim⟩
  choose v hv using pts
  refine ⟨⟨U,L,by rw [hd];exact hu,filter_subset _ _,by omega,v,hv,?_⟩,hc⟩
  intro k hk y hy
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hk
  have he := eq_of_subset_of_card_le hy (by
    have := card_erase_add_one h₁
    rw [(hs _).card,hd]
    omega)
  exact h₂ (mem_filter.mpr ⟨h₁,y,he.symm⟩)

end RankCompetition.NR01.Odd.Cubic
