module

public import RankCompetition.NR01.TransferTenSplit

/-! In a connected sparse graph on at most ten vertices,
some vertex of degree at most two is not a cut vertex. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.Peel
open RankCompetition.NR01.Odd.Slice

open CapGeometry

variable {A B : NineSets} {X Y Z T : Atom}

lemma Branch.one_port (h : Branch A X B) (hc : Connected A) :
    ∃ Y ∈ B, ∀ Z ∈ B, Adj X Z → Z = Y := by
  obtain ⟨Y,hy,hy'⟩ := h.adjacent hc
  obtain ⟨U,hu,hu'⟩ := h.flip.adjacent hc
  have he : U ∉ B := fun hU => (mem_sdiff.mp hu).2 (mem_insert_of_mem hU)
  refine ⟨Y,hy,fun Z hz hZ => ?_⟩
  by_contra hn
  have hs : {U,Y,Z} ⊆ near A X := insert_subset hu' (insert_subset hy'
    (singleton_subset_iff.mpr (mem_near.mpr ⟨h.sub hz,hZ⟩)))
  have hh := (card_le_card hs).trans h.degree
  have huY : U ≠ Y := fun e => he (e.symm ▸ hy)
  have huZ : U ≠ Z := fun e => he (e.symm ▸ hz)
  rw [card_insert_of_notMem (by simp [huY,huZ]),card_insert_of_notMem (by simp [Ne.symm hn]),
    card_singleton] at hh
  omega

lemma Branch.large (h : Branch A X B) (hc : Connected A) (hs : Simple A) (hp : Sparse A)
    (hm : Smallest A B) (hn : ∀ Y, ¬ Tip A Y) : 5 ≤ B.card := by
  by_contra! hlt
  obtain ⟨Y,hy,hY⟩ := h.one_port hc
  have ge (Z) (hz : Z ∈ B) : 3 ≤ (near A Z).card := by
    by_contra! hl
    exact h.smaller hc hm hz (by omega) (hn Z)
  have hs₁ (Z) (hz : Z ∈ B) (hne : Z ≠ Y) : near A Z = B.erase Z := by
    have hsub : near A Z ⊆ B.erase Z := by
      intro U hu
      obtain ⟨hU,hadj⟩ := mem_near.mp hu
      have hnx : U ≠ X := fun e => hne (hY Z hz (by rw [← e]; exact hadj.symm))
      exact mem_erase.mpr ⟨(hadj.ne (hs.1 _ (h.sub hz))).symm,h.stop _ hz _ hU hadj hnx⟩
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_erase_of_mem hz]
    have := ge Z hz
    omega
  obtain ⟨U,hu,hU⟩ := hp B h.sub h.left
  have hye : U = Y := by
    by_contra hne
    have he : near B U = near A U :=
      Subset.antisymm (near_le h.sub U) (fun Z hz =>
        mem_near.mpr ⟨(mem_erase.mp ((hs₁ U hu hne) ▸ hz : Z ∈ B.erase U)).2,(mem_near.mp hz).2⟩)
    have := ge U hu
    rw [he] at hU
    omega
  subst U
  have sub : B.erase Y ⊆ near B Y := by
    intro Z hz
    obtain ⟨hne,hz'⟩ := mem_erase.mp hz
    have he : Y ∈ near A Z := by rw [hs₁ Z hz' hne]; exact mem_erase.mpr ⟨hne.symm,hy⟩
    exact mem_near.mpr ⟨hz',(mem_near.mp he).2.symm⟩
  have hv := (card_le_card sub).trans hU
  rw [card_erase_of_mem hy] at hv
  have hx : near A Y ⊆ insert X (B.erase Y) := by
    intro Z hz
    obtain ⟨hz',hadj⟩ := mem_near.mp hz
    by_cases hne : Z = X
    · exact mem_insert.mpr (.inl hne)
    exact mem_insert_of_mem (mem_erase.mpr ⟨(hadj.ne (hs.1 _ (h.sub hy))).symm,
      h.stop _ hy _ hz' hadj hne⟩)
  have hr := (card_le_card hx).trans (card_insert_le _ _)
  rw [card_erase_of_mem hy] at hr
  have := ge Y hy
  have hx' : B.card = 3 := by omega
  obtain ⟨Z,hz⟩ := card_pos.mp (show 0 < (B.erase Y).card by rw [card_erase_of_mem hy,hx'];decide)
  obtain ⟨hne,hz'⟩ := mem_erase.mp hz
  have hl := ge Z hz'
  rw [hs₁ Z hz' hne,card_erase_of_mem hz',hx'] at hl
  omega

lemma tip_exists (h : Connected A) (hs : Simple A) (hp : Sparse A)
    (ha : A.Nonempty) (hl : A.card ≤ 10) : ∃ X, Tip A X := by
  by_contra! hn
  let K := A.powerset.filter fun B => ∃ X, Branch A X B
  have he : K.Nonempty := by
    obtain ⟨X,hx,hd⟩ := hp A (Subset.refl _) ha
    obtain ⟨B,hB⟩ := branch_of_no_tip hx hd (hn X)
    exact ⟨B,mem_filter.mpr ⟨mem_powerset.mpr hB.sub,X,hB⟩⟩
  obtain ⟨B,hB,hm⟩ := K.exists_min_image Finset.card he
  obtain ⟨X,hx⟩ := (mem_filter.mp hB).2
  have hh : Smallest A B := fun Y C hc => hm C (mem_filter.mpr ⟨mem_powerset.mpr hc.sub,Y,hc⟩)
  have hu := hx.large h hs hp hh hn
  have hv := hh _ _ hx.flip
  rw [card_sdiff_of_subset (insert_subset hx.center hx.sub),card_insert_of_notMem hx.away] at hv
  omega

end RankCompetition.NR01.Odd.Ten.Peel
