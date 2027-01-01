import PgEdges

namespace Crown
open Equiv Equiv.Perm

variable {A B : Type} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]
  {G : Subgroup (Perm (A × B))} {i : A}

theorem make_frame (hG : Full G) {L : Finset A}
    (hi : i ∉ L)
    (hl : max 5 (Fintype.card B + 1) ≤ (insert i L).card)
    (hr : max 5 (Fintype.card B + 1) ≤ Lᶜ.card) :
    ∃ f : A → Perm B, f i = 1 ∧ alternatingGroup A ≤ level G f ∧
      ∀ a, i ≠ a → ∃ g ∈ G, ∀ z, g (i,z) = (a,f a z) := by
  obtain ⟨hl1,hl2⟩ := max_le_iff.mp hl
  obtain ⟨hr1,hr2⟩ := max_le_iff.mp hr
  have hic : i ∈ Lᶜ := Finset.mem_compl.mpr hi
  have parts : ∀ a, ∃ R : Perm B, (a = i → R = 1) ∧
      (i ≠ a → Shift G (if a ∈ L then insert i L else Lᶜ) i a R) := by
    intro a
    by_cases e : i = a
    · exact ⟨1,fun _ => rfl,fun n => False.elim (n e)⟩
    by_cases h : a ∈ L
    · obtain ⟨R,z⟩ := pick_row hG hl1 hl2 (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem h) e
      rw [ite_eq_left h]
      exact ⟨R,fun w => False.elim (e w.symm),fun _ => z⟩
    obtain ⟨R,z⟩ := pick_row hG hr1 hr2 hic (Finset.mem_compl.mpr h) e
    rw [ite_eq_right h]
    exact ⟨R,fun w => False.elim (e w.symm),fun _ => z⟩
  choose f hf hrw using parts
  have fi := hf i rfl
  refine ⟨f,fi,?_,?_⟩
  · apply two_shifts (L := L) fi
    · intro a ha ia
      simpa only [ite_eq_left ha] using hrw a ia
    · intro b hb ib
      rw [Finset.insert_eq_of_mem hic]
      simpa only [ite_eq_right hb] using hrw b ib
    · rw [Finset.card_insert_of_notMem hi] at hl1
      obtain ⟨a,ha,e⟩ := Finset.exists_mem_ne (show 1 < L.card by omega) i
      exact ⟨a,ha,e.symm⟩
    · obtain ⟨b,hb,e⟩ := Finset.exists_mem_ne (show 1 < Lᶜ.card by omega) i
      exact ⟨b,Finset.mem_compl.mp hb,e.symm⟩
  · intro a ia
    obtain ⟨g,_,hg,_,_,_,h⟩ := hrw a ia
    exact ⟨g,hg,h⟩

theorem pure (hG : Full G)
    (h : 2 * max 5 (Fintype.card B + 1) ≤ Fintype.card A + 1)
    (x : A) :
    ∃ f : A → Perm B, f x = 1 ∧
      (∀ s ∈ alternatingGroup A, move f s ∈ G) ∧
      ∀ a, x ≠ a → ∃ g ∈ G, ∀ z, g (x,z) = (a,f a z) := by
  let d := max 5 (Fintype.card B + 1)
  have hn : d-1 ≤ (Finset.univ.erase x).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    dsimp [d]; omega
  obtain ⟨L,hu,he⟩ := Finset.exists_subset_card_eq hn
  have hi : x ∉ L := fun h' => (Finset.mem_erase.mp (hu h')).1 rfl
  obtain ⟨f,hf,hj,hx⟩ := make_frame hG hi (by
      rw [Finset.card_insert_of_notMem hi,he]; dsimp [d]; omega)
    (by rw [Finset.card_compl,he]; dsimp [d]; omega)
  exact ⟨f,hf,fun _ hv => hj hv,hx⟩

end Crown
