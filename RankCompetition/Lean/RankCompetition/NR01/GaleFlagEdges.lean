module

public import RankCompetition.NR01.GaleFlagGeneric
public import RankCompetition.NR01.OddStar

/-!
# The two endpoints over any feasible four labels
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

open Slice

variable {V W : Submodule ℝ E} {u v b c x y : E} {R S : Finset (Fin 9)}

theorem Anchor.other (h : Anchor V u b) (g : General V) (hd : finrank ℝ V = 6)
    (hR : R.card = 4) (x : Points (tangent V u) b) (hx : R ⊆ active x.val) :
    ∃ y : Points (tangent V u) b, y ≠ x ∧ active y.val ≠ active x.val ∧
      R ⊆ active y.val ∧ ∀ z : Points (tangent V u) b, R ⊆ active z.val → z = x ∨ z = y := by
  obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show R.card < (active x.val).card by rw [hR,h.active_card g hd];decide)
  have he : insert i R = active x.val := eq_of_subset_of_card_le
    (insert_subset hi hx) (by rw [card_insert_of_notMem hn,hR,h.active_card g hd])
  obtain ⟨D,hD⟩ := directions_of_basis (h.simple g)
  obtain ⟨y,_,_,_,hy,hkeep,_⟩ := hD.pivot h.no_ray x hi
  have hne : active y.val ≠ active x.val := fun e => hy (e.symm ▸ hi)
  refine ⟨y,fun e => hne (congrArg (fun z => active z.val) e),hne,
    fun k hk => hkeep k (hx hk) (fun e => hn (e ▸ hk)),?_⟩
  intro z hz
  by_cases hzi : i ∈ active z.val
  · have hsub := insert_subset hzi hz
    rw [he] at hsub
    exact Or.inl (Subtype.ext (x.property.unique z.property.1.1 hsub)).symm
  apply Or.inr
  apply same_ray hi hzi hy _ hkeep
  intro k hk hki
  rw [← he] at hk
  exact hz ((mem_insert.mp hk).resolve_left hki)

theorem Anchor.two (h : Anchor V u b) (g : General V) (hd : finrank ℝ V = 6)
    (hR : R.card = 4) (x : Points (tangent V u) b) (hx : R ⊆ active x.val) :
    (univ.filter (fun y : Points (tangent V u) b => R ⊆ active y.val)).card = 2 := by
  obtain ⟨y,hne,_,hy,he⟩ := h.other g hd hR x hx
  have heq : univ.filter (fun y : Points (tangent V u) b => R ⊆ active y.val) = {x,y} := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    exact ⟨he z,by rintro (rfl|rfl) <;> assumption⟩
  rw [heq,card_insert_of_notMem (by simpa using hne.symm : x ∉ ({y} : Finset _)),card_singleton]

theorem Anchor.zero_or_two (h : Anchor V u b) (g : General V) (hd : finrank ℝ V = 6)
    (hR : R.card = 4) :
    let count := (univ.filter (fun y : Points (tangent V u) b => R ⊆ active y.val)).card
    count = 0 ∨ count = 2 := by
  dsimp only
  by_cases hx : ∃ x : Points (tangent V u) b, R ⊆ active x.val
  · obtain ⟨x,hx⟩ := hx
    exact Or.inr (h.two g hd hR x hx)
  push Not at hx
  left
  exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hm => hx x (mem_filter.mp hm).2)


end RankCompetition.NR01.Gale.Flag
