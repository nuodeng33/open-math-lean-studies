module

public import RankCompetition.NR01.CapLayer

/-!
On a flat transverse direction every center replaces that direction by the same outside label. The proof uses only incidence and common cardinalities.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open Nine (code test_code code_inj code_lt code_insert)

variable {A H : Family} {U L X Y : Face} {i k : Label}
    {bs : List Chunk} {p w t : ℕ}

theorem exits (ha : Frame A) (hk : k ∈ transverse A U)
    (hx : X ∈ block A U) :
    ∃ e ∉ U, insert e (X.erase k) ∈ A ∧ arrow X k (insert e (X.erase k)) := by
  have hkx := (mem_filter.mp hk).2 X hx
  have hx' := (mem_filter.mp hx).1
  obtain ⟨Z,hZ,hz⟩ := ha.move _ hx' k hkx
  have hn : ¬ Z ⊆ U := fun h => hz.2.1 ((mem_filter.mp hk).2 _ (mem_filter.mpr ⟨hZ,h⟩))
  obtain ⟨e,he,hn⟩ := not_subset.mp hn
  have he' : e ∉ X.erase k := fun h => hn ((mem_filter.mp hx).2 (mem_erase.mp h).2)
  have heq : insert e (X.erase k) = Z := by
    apply eq_of_subset_of_card_le (insert_subset he hz.2.2)
    rw [card_insert_of_notMem he',card_erase_of_mem hkx,ha.complete _ hx',ha.complete _ hZ]
  refine ⟨e,hn,?_⟩
  rw [heq]
  exact ⟨hZ,hz⟩

theorem same_exit (ha : Frame A) (hk : k ∈ transverse A U)
    (hx : X ∈ block A U) (hy : Y ∈ block A U) (hxy : X ≠ Y)
    {e f : Label} (he : e ∉ U) (hf : f ∉ U)
    (h : adj (insert e (X.erase k)) (insert f (Y.erase k))) : e = f := by
  by_contra hef
  let Z := insert e (X.erase k) ∩ insert f (Y.erase k)
  have hz : Z.card = 4 := h
  have hsub : Z ⊆ X.erase k ∩ Y.erase k := by
    intro i hi0
    obtain ⟨hi1,hj1⟩ := mem_inter.mp hi0
    rcases mem_insert.mp hi1 with rfl|hi
    · rcases mem_insert.mp hj1 with h|h
      · exact (hef h).elim
      exact (he ((mem_filter.mp hy).2 (mem_erase.mp h).2)).elim
    rcases mem_insert.mp hj1 with rfl|hj
    · exact (hf ((mem_filter.mp hx).2 (mem_erase.mp hi).2)).elim
    exact mem_inter.mpr ⟨hi,hj⟩
  have hx' := (mem_filter.mp hk).2 _ hx
  have hy' := (mem_filter.mp hk).2 _ hy
  have h₁ : Z = X.erase k := eq_of_subset_of_card_le (hsub.trans inter_subset_left)
    (by rw [hz,card_erase_of_mem hx',ha.complete X (mem_filter.mp hx).1])
  have h₂ : Z = Y.erase k := eq_of_subset_of_card_le (hsub.trans inter_subset_right)
    (by rw [hz,card_erase_of_mem hy',ha.complete Y (mem_filter.mp hy).1])
  apply hxy
  calc
    X = insert k (X.erase k) := (insert_erase hx').symm
    _ = insert k (Y.erase k) := by rw [← h₁,h₂]
    _ = Y := insert_erase hy'

theorem flat_exit (ha : Frame A) (hk : k ∈ transverse A U)
    (hb : (block A U).Nonempty) (hf : flat A U k) :
    ∃ e ∉ U, ∀ X ∈ block A U, insert e (X.erase k) ∈ A := by
  obtain ⟨X,hx⟩ := hb
  obtain ⟨e,he,hZ,hz⟩ := exits ha hk hx
  refine ⟨e,he,fun Y hy => ?_⟩
  by_cases h : X = Y
  · exact h ▸ hZ
  obtain ⟨f,hf',hT,ht⟩ := exits ha hk hy
  rw [same_exit ha hk hx hy h he hf' (hf X hx Y hy h _ hZ _ hT hz ht)]
  exact hT

end RankCompetition.NR01.Odd.Ten.Verify
