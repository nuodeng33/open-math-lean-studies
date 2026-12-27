module

public import RankCompetition.NR01.TransferNineFamily

/-! The masks in one coordinate determine the entire
family by parity. This recovers masks away from that
coordinate without further geometric assumptions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

variable {V : Family} {A S T : Pattern}

def tops (V : Family) : Family := (usingLabel V 8).image fun A => A.erase 8

lemma mem_tops : T ∈ tops V ↔ 8 ∉ T ∧ insert 8 T ∈ V := by
  constructor
  · intro h
    obtain ⟨A,hA,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_filter.mp hA
    exact ⟨notMem_erase _ _,by rw [insert_erase hb];exact ha⟩
  rintro ⟨hn,hm⟩
  exact mem_image.mpr ⟨insert 8 T,mem_filter.mpr ⟨hm,mem_insert_self _ _⟩,erase_insert hn⟩

lemma top_count (V : Family) : (tops V).card = (usingLabel V 8).card := by
  apply card_image_of_injOn
  intro S hs T ht he
  exact (insert_erase (mem_filter.mp hs).2).symm.trans ((congrArg (insert 8) he).trans
    (insert_erase (mem_filter.mp ht).2))

lemma Regular.top_three (h : Regular V) (ht : T ∈ tops V) : T.card = 3 := by
  obtain ⟨hn,hm⟩ := mem_tops.mp ht
  have hh := h.four _ hm
  rw [card_insert_of_notMem hn] at hh
  omega

lemma Regular.top_parity (h : Regular V) (hs : S.card = 4) :
    Odd (below (tops V) S).card ↔ S ∈ V := by
  by_cases he : 8 ∈ S
  · have hh : below (tops V) S = (if S ∈ V then {S.erase 8} else ∅) := by
      ext T
      rw [below,mem_filter]
      constructor
      · rintro ⟨ht,hl⟩
        have hn := mem_tops.mp ht
        have heq : insert 8 T = S := eq_of_subset_of_card_le (insert_subset he hl)
          (by rw [h.four _ hn.2,hs])
        have hv : S ∈ V := heq ▸ hn.2
        simp only [hv,↓reduceIte,mem_singleton]
        rw [← heq,erase_insert hn.1]
      split
      · rename_i hm
        intro ht
        rw [mem_singleton] at ht
        subst T
        exact ⟨mem_tops.mpr ⟨notMem_erase _ _,by rw [insert_erase he];exact hm⟩,erase_subset _ _⟩
      simp
    rw [hh]
    split <;> simp_all
  let U := below V (insert 8 S)
  let D := (below (tops V) S).image fun T => insert 8 T
  have hd : D.card = (below (tops V) S).card := by
    apply card_image_of_injOn
    intro A ha B hb he
    have hm := congrArg (fun T : Pattern => T.erase 8) he
    simp only [erase_insert (mem_tops.mp (mem_filter.mp ha).1).1,
      erase_insert (mem_tops.mp (mem_filter.mp hb).1).1] at hm
    exact hm
  have hu : D = U.erase S := by
    ext R
    constructor
    · intro hr
      obtain ⟨T,ht,rfl⟩ := mem_image.mp hr
      obtain ⟨ht,hs⟩ := mem_filter.mp ht
      exact mem_erase.mpr ⟨fun h' => he (h' ▸ mem_insert_self _ _),
        mem_filter.mpr ⟨(mem_tops.mp ht).2,insert_subset_insert _ hs⟩⟩
    intro hR
    obtain ⟨hne,hr⟩ := mem_erase.mp hR
    obtain ⟨hr,hsub⟩ := mem_filter.mp hr
    have hsub' : R.erase 8 ⊆ S := fun _ hl =>
      (mem_insert.mp (hsub (mem_erase.mp hl).2)).resolve_left (mem_erase.mp hl).1
    have h₈ : 8 ∈ R := by
      by_contra h'
      rw [erase_eq_of_notMem h'] at hsub'
      exact hne (eq_of_subset_of_card_le hsub' (by rw [hs,h.four _ hr]))
    exact mem_image.mpr ⟨R.erase 8,mem_filter.mpr ⟨mem_tops.mpr
      ⟨notMem_erase _ _,by rw [insert_erase h₈];exact hr⟩,hsub'⟩,insert_erase h₈⟩
  have he' : S ∈ U ↔ S ∈ V := by simp [U,below]
  have hh : U.card = 0 ∨ U.card = 2 := h.pairs _ (by rw [card_insert_of_notMem he,hs])
  rw [← hd,hu,← he']
  by_cases hm : S ∈ U
  · have hp : 0 < U.card := card_pos.mpr ⟨_,hm⟩
    rw [card_erase_of_mem hm,hh.resolve_left hp.ne']
    simp [hm]
  rw [erase_eq_of_notMem hm]
  rcases hh with hh|hh <;> simp [hh,hm]

end RankCompetition.NR01.Odd.Nine
