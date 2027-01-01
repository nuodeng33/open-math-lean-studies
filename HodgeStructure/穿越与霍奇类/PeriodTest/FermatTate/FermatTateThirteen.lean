import FermatTateSupport

namespace FermatTate
noncomputable section

def SixWordSupport (D : Finset Labels) : Prop :=
  Boundary D ∧ ∀ J ∈ D, J.Nonempty ∧ Even J.card ∧ ∀ p ∈ J, Name p

theorem apex_large {D : Finset Labels} {J : Labels} {p : ℕ}
    (h : SixWordSupport D) (hj : Apex D J) (hp : p ∈ J) (hl : 11 ≤ p) :
    J.card = 2 ∧ (∏ q ∈ J, q) ∈ thirteen := by
  obtain ⟨hn,⟨k,hk⟩,hm⟩ := h.2 J hj.1
  obtain ⟨T,hs,ht,hf⟩ := apex_profile h.1 hj hp (Or.inl hl)
  have f := large_profile hf ht hl (hm p hp)
  have hc := (Finset.card_le_card hs).trans (funnel_card f)
  have hce := Finset.card_erase_of_mem hp
  have hcn := Finset.card_pos.mpr hn
  have h2 : J.card = 2 := by omega
  refine ⟨h2,?_⟩
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (show (J.erase p).card = 1 by omega)
  have he : q ∈ J.erase p := by simp [hq]
  have hne := (Finset.mem_erase.mp he).1
  have hM := funnel_pair f (hs he)
  rw [←Finset.insert_erase hp,hq,Finset.prod_pair hne.symm]
  exact hM

theorem apex_small {D : Finset Labels} {J : Labels}
    (h : SixWordSupport D) (hj : Apex D J)
    (hs : J ⊆ ({3,4,5,7}:Labels)) :
    J.card = 2 ∧ (∏ q ∈ J, q) ∈ thirteen := by
  obtain ⟨hn,⟨k,hk⟩,_⟩ := h.2 J hj.1
  have hne : J ≠ {3,4,5,7} := by
    rintro rfl
    obtain ⟨T,hT,_,hf⟩ := apex_profile (p:=7) h.1 hj (by decide)
      (Or.inr ⟨rfl,by decide,by decide,by decide⟩)
    exact no_triple_at_seven hf (hT (by decide)) (hT (by decide)) (hT (by decide))
  have hcn := Finset.card_pos.mpr hn
  have hc := Finset.card_lt_card (show J ⊂ {3,4,5,7} from
    ⟨hs,fun e => hne (Finset.Subset.antisymm hs e)⟩)
  have hd : ({3,4,5,7}:Labels).card = 4 := by decide
  have h2 : J.card = 2 := by omega
  refine ⟨h2,?_⟩
  obtain ⟨p,q,e,rfl⟩ := Finset.card_eq_two.mp h2
  rw [Finset.prod_pair e]
  exact small_pair (hs (by simp)) (hs (by simp)) e


theorem thirteen_support {D : Finset Labels} (h : SixWordSupport D)
    (I : Labels) (hi : I ∈ D) : I.card = 2 ∧ (∏ q ∈ I, q) ∈ thirteen := by
  obtain ⟨J,he,hj⟩ := apex_exists hi
  have key : J.card = 2 ∧ (∏ q ∈ J, q) ∈ thirteen := by
    by_cases hl : ∃ p ∈ J, 11 ≤ p
    · obtain ⟨p,hp,h11⟩ := hl
      exact apex_large h hj hp h11
    · apply apex_small h hj
      intro p hp
      have hn : ¬ 11 ≤ p := fun e => hl ⟨p,hp,e⟩
      have hs := small_name ((h.2 J hj.1).2.2 _ hp)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  obtain ⟨hn,⟨k,hk⟩,_⟩ := h.2 I hi
  have hc := Finset.card_pos.mpr hn
  have hji : J.card ≤ I.card := by have h2 := key.1; omega
  rw [Finset.eq_of_subset_of_card_le he hji]
  exact key

end
end FermatTate
