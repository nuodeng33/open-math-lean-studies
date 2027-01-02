import RowParityPad

namespace RowParity

open Finset
open scoped Classical

theorem width_table (κ : Type) [Fintype κ] (e : ℕ) :
    ∃ (ι : Type) (_inst : Fintype ι) (f : ι → κ → Bool),
      Fintype.card ι = 2 ^ Fintype.card κ + 2 * e ∧
      ∀ s, Paired f univ s ↔ s.card < Fintype.card κ := by
  let F : Finset (Finset κ) := {univ}
  refine ⟨BlockRows F ⊕ (Fin e × Bool),inferInstance,pad (bits F) false e,?_,?_⟩
  · rw [pad_count,row_count]
    simp [F]
  have hm : MinimalBlocks F := by
    unfold MinimalBlocks F
    simp
  intro s
  rw [pad_pair,family_iff hm]
  simp only [F,mem_singleton, forall_eq]
  constructor
  · intro he
    simpa using card_lt_card (show s ⊂ univ from ⟨subset_univ s,he⟩)
  · intro hs hi
    have h := card_le_card hi
    rw [card_univ] at h
    omega

theorem width_at (k e : ℕ) :
    ∃ (ι : Type) (_inst : Fintype ι) (f : ι → Fin k → Bool),
      Fintype.card ι = 2 ^ k + 2 * e ∧ Critical f univ univ ∧
      ∀ s, Paired f univ s ↔ s.card < k := by
  obtain ⟨ι,I,f,hc,ht⟩ := width_table (Fin k) e
  rw [Fintype.card_fin] at hc ht
  refine ⟨ι,I,f,hc,⟨?_,fun t hit => ?_⟩,ht⟩
  · rw [good_iff_paired,ht]
    simp
  · rw [good_iff_paired,ht]
    simpa using card_lt_card hit

end RowParity
