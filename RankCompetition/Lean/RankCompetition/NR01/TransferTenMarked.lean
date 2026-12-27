module

public import RankCompetition.NR01.TransferTenCircle
public import RankCompetition.NR01.TransferTenPeel

/-! At a two-label birth the three-label star closes into a
cycle. Its vertices need only be marked once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.Peel
open RankCompetition.NR01.Odd.Slice

open CapGeometry

variable {A B : NineSets} {X Y Z T : Atom}

lemma close_star (hs : Simple (insert X A)) (ht : Together (insert X A)) (ha : Together A)
    (hn : X ∉ A) (hc : T.card = 3) (hx : T ⊆ X)
    (hy : Y ∈ near (hits A T) X) (hz : Z ∈ near (hits A T) X) (hne : Y ≠ Z) :
    ∀ U ∈ hits (insert X A) T, Covered (insert X A) U := by
  have he : hits (insert X A) T = insert X (hits A T) := by
    ext U
    rw [mem_hits,mem_insert,mem_insert,mem_hits]
    exact ⟨fun h => h.1.imp_right (fun h' => ⟨h',h.2⟩),by
      rintro (rfl|⟨h,h'⟩)
      · exact ⟨.inl rfl,hx⟩
      exact ⟨.inr h,h'⟩⟩
  have hh : 2 ≤ (near (hits A T) X).card := one_lt_card.mpr ⟨_,hy,_,hz,hne⟩
  have hrow : Complete (hits A T) :=
    fun _ hu => hs.1 _ (mem_insert_of_mem (mem_hits.mp hu).1)
  have ne : X ∉ hits A T := by simp [hn]
  have hg : ∀ U ∈ hits (insert X A) T, (near (hits (insert X A) T) U).card = 2 := by
    rw [he]
    exact closed_cycle hrow (ha T) ⟨Y,(mem_near.mp hy).1⟩ ne (hs.1 _ (mem_insert_self _ _)) hh
      (by rw [← he]; exact fun _ hu => star_degree hs hc hu)
  exact fun U hu => ⟨_,filter_subset _ _,hu,ht T,hg⟩

lemma pair_close (hs : Simple (insert X A)) (ht : Together (insert X A)) (ha : Together A)
    (hn : X ∉ A) {D : Atom} (hb : Birth A X D) (hc : D.card = 2) :
    ∀ U ∈ hits (insert X A) (X \ D), Covered (insert X A) U := by
  have hX := hs.1 _ (mem_insert_self X A)
  have hex (i : Fin 9) (hi : i ∈ D) :
      ∃ Y ∈ near (hits A (X \ D)) X, i ∉ Y ∧ X.erase i ⊆ Y := by
    obtain ⟨Y,hy,hY⟩ := (hb.2 (X.erase i) (erase_subset _ _)).mpr
      (fun h => (mem_erase.mp (h hi)).1 rfl)
    have hh := drop_edge hX (hs.1 _ (mem_insert_of_mem hy))
      (show X ≠ Y from fun he => hn (he.symm ▸ hy)) (hb.1 hi) hY
    have hsub : X \ D ⊆ Y := by
      intro k hk
      exact hY (mem_erase.mpr ⟨fun e => (mem_sdiff.mp hk).2 (e.symm ▸ hi),(mem_sdiff.mp hk).1⟩)
    exact ⟨Y,mem_near.mpr ⟨mem_hits.mpr ⟨hy,hsub⟩,hh.1⟩,hh.2,hY⟩
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < D.card by omega)
  obtain ⟨Y,hy,hi',_⟩ := hex i hi
  obtain ⟨Z,hz,_,hz'⟩ := hex j hj
  have hne : Y ≠ Z := fun e => hi' (e.symm ▸ hz' (mem_erase.mpr ⟨hij,hb.1 hi⟩))
  have hh : (X \ D).card = 3 := by rw [card_sdiff_of_subset hb.1,hX,hc]
  exact close_star hs ht ha hn hh sdiff_subset hy hz hne

end RankCompetition.NR01.Odd.Ten.Peel
