module

public import RA18.SparseClique

/-! Every outside label is effective in a genuine multiple exchange
from any tight selection of a minimum obstruction. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
  {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

/-- In particular the witness cannot be obtained by replacing only
a single row of the original tight selection. -/
theorem multiple_exchange (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hc : I.card = r) (hp : ∀ x, 0 ≤ gap A w I x) (j : ι) (hj : j ∉ I) :
    ∃ T : Finset ι, Effective A w T j ∧ ∃ k ∈ T, k ∉ I ∧ k ≠ j := by
  classical
  let U := insert j I
  have hU : U.card = r+1 := by rw [show U = _ from rfl,card_insert_of_notMem hj,hc]
  obtain ⟨u,hu,x,hx⟩ := missing_deletion hm.full hm.pos ht hm.lost hU
  have hu' : u ∈ I := by
    rcases mem_insert.mp hu with he|he
    · rw [he,show U = insert j I from rfl,erase_insert hj] at hx
      exact ((hp x).not_gt hx).elim
    exact he
  have hcount := contact_count hm j
  by_contra! hn
  have hs : contactsAt A w j ⊆ (I.erase u).image (fun i => U.erase i) := by
    intro T hT
    have he : Effective A w T j := (mem_filter.mp hT).2
    have htu : T ⊆ U := by
      intro k hk
      by_cases hki : k ∈ I
      · exact mem_insert_of_mem hki
      exact mem_insert.mpr (Or.inl (hn T he k hk hki))
    have hne : ¬ U ⊆ T := fun h => by
      have hle := card_le_card h
      rw [hU,he.card] at hle
      omega
    obtain ⟨i,hi,hni⟩ := not_subset.mp hne
    have hsub : T ⊆ U.erase i := by
      intro v hv
      exact mem_erase.mpr ⟨fun h => hni (h ▸ hv),htu hv⟩
    have heq : T = U.erase i := eq_of_subset_of_card_le hsub (by
      rw [card_erase_of_mem hi,hU,he.card,Nat.add_sub_cancel])
    have hne' : i ≠ u := by
      intro h
      rw [← h,← heq] at hx
      exact (he.psd x).not_gt hx
    have hi' : i ∈ I := (mem_insert.mp hi).resolve_left fun h => hni (h.symm ▸ he.mem)
    exact mem_image.mpr ⟨i,mem_erase.mpr ⟨hne',hi'⟩,heq.symm⟩
  have hv := hcount.trans ((card_le_card hs).trans card_image_le)
  rw [← hc] at hv
  exact (card_erase_lt_of_mem hu').not_ge hv

end RA18.Weight
