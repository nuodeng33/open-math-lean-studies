module

public import RankCompetition.NR01.TransferNineFullRoster
public import RankCompetition.NR01.TransferNineShort8
public import RankCompetition.NR01.TransferNineShort10
public import RankCompetition.NR01.TransferNineShort12
public import RankCompetition.NR01.TransferNineShort18
public import RankCompetition.NR01.TransferNineShort20
public import RankCompetition.NR01.TransferNineShort24
public import RankCompetition.NR01.TransferNineShort36
public import RankCompetition.NR01.TransferNineShort42
public import RankCompetition.NR01.TransferNineShort44

/-! For any generic five-dimensional orthant slice with at
least twenty-five vertices, after relabeling its positive
supports form one of the 276 lists. There is no condition
on the projection and no symmetry hypothesis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

variable {W : Submodule ℝ Vector} {b : Vector}

lemma all_short (a : ℕ) (ha : a ∈ candidates) (hs : 12 ≤ (possibilities a).length) : Done a := by
  simp only [candidates,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · revert hs
    exact fun h => False.elim ((by decide : ¬12 ≤ (possibilities 0).length) h)
  · exact False.elim ((by decide : ¬12 ≤ (possibilities 2).length) hs)
  · exact False.elim ((by decide : ¬12 ≤ (possibilities 4).length) hs)
  · exact Short8.done
  · exact Short10.done
  · exact Short12.done
  · exact Short18.done
  · exact Short20.done
  · exact Short24.done
  · exact Short36.done
  · exact Short42.done
  exact Short44.done

theorem generic_roster (hg : Generic W b) (hr : NoRay W) (hd : finrank ℝ W = 5)
    (hc : 25 ≤ Fintype.card (Points W b)) : Catalogued W b := by
  rcases (limited hg hr hd hc).2.2 with ht|ht|ht
  · exact short_sweep (genericLayer hg hr hd hc) (.inl ht) all_short
  · exact short_sweep (genericLayer hg hr hd hc) (.inr ht) all_short
  have hu := (hg.nine_count hr (Fintype.card_fin 9) hd).2 (by omega)
  have hf : FullNine W b := ⟨hd,ht,fun v => hg.basis v.property,fun _ h =>
    faces_cover (by decide) (by rw [hu.2,Fintype.card_fin];decide) h⟩
  let F : NineSlice W b := ⟨hf,hr,Fintype.card_fin 9,fun x => Classical.choice (hf.stars hr x)⟩
  obtain ⟨e,A,ha,he⟩ := full_roster F
  exact ⟨e,A,List.mem_append.mpr (.inl ha),he⟩

theorem generic_relabel (hg : Generic W b) (hr : NoRay W) (hd : finrank ℝ W = 5)
    (hc : 25 ≤ Fintype.card (Points W b)) :
    ∃ (p : Equiv.Perm Label) (A : List ℕ), A ∈ roster ∧
      ∀ m : ℕ, m ∈ A ↔ ∃ x : Points W b, code ((active x.val)ᶜ.image p) = m := by
  obtain ⟨e,A,ha,he⟩ := generic_roster hg hr hd hc
  refine ⟨e.symm,A,ha,fun m => ?_⟩
  rw [← List.mem_toFinset,← he]
  constructor
  · intro hm
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hm
    obtain ⟨v,rfl⟩ := mem_family.mp hS
    exact ⟨v,rfl⟩
  rintro ⟨v,rfl⟩
  exact mem_image.mpr ⟨mask e v,mem_family.mpr ⟨v,rfl⟩,rfl⟩

end RankCompetition.NR01.Odd.Nine
