import TwinRowsOdd

namespace TwinRows

open Function Finset
open scoped Classical

variable {I J P : Type*} [Fintype P] (c : P → J) (r : J → ℕ)

theorem limited (q : P → Room r) (hq : Injective q)
    (hb : ∀ p, (q p).1 = c p) (j : J) : (fibre c j).card ≤ r j := by
  have hs : (fibre c j).image q ⊆ univ.image (fun a : Fin (r j) =>
      (⟨j,a⟩ : Room r)) := by
    rintro _ hp
    obtain ⟨p,hmem,rfl⟩ := mem_image.mp hp
    have h := (hb p).trans ((in_fibre c p j).mp hmem)
    rw [← h]
    exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have hc := (card_le_card hs).trans card_image_le
  simpa only [card_image_of_injective _ hq,card_univ,Fintype.card_fin] using hc

theorem bounded [Fintype I] [Fintype J] (m : I × Bool → J)
    (h : ∀ j, (fibre m j).card ≤ r j * 2) :
    ∃ a, ∀ b j, (fibre (fun i => m (i,flip a b i)) j).card ≤ r j := by
  obtain ⟨f,hf,hb⟩ := allocate m r h
  obtain ⟨a,ha⟩ := split f hf
  exact ⟨a, fun b => limited _ r _ (ha b) fun i => hb (i,flip a b i)⟩

end TwinRows
