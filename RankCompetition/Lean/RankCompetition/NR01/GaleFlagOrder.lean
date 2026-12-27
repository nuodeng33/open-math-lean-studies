module

public import RankCompetition.NR01.GaleFlagStrict
public import RankCompetition.NR01.GaleFlagCrossing

/-!
# The common cyclic order of the incident supports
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

theorem cycle (h : Anchor V u b) (g : General V) (hd : finrank ℝ V = 6)
    (h' : Anchor W v c) (g' : General W) (hd' : finrank ℝ W = 6)
    (hf : Perp V ≤ W)
    (hn : 25 ≤ (univ.filter fun x : Seats V u b =>
      ∃ y : Seats W v c, Disjoint (support x.val) (support y.val)).card) :
    ∃ L : ℕ, ∃ _ : NeZero L, 25 ≤ L ∧ Nonempty (Cycle V W u v b c L) := by
  let D := table h g hd h' g' hd' hf
  have he : ∀ x : Seats V u b, ∀ y : Seats W v c, D.S x y = 0 ↔
      Disjoint (support x.val) (support y.val) := fun _ _ => seats_zero _ _
  have hn' : 25 ≤ (univ.filter fun x => ∃ y, D.S x y = 0).card := by
    simp only [he]
    exact hn
  obtain ⟨x,hx⟩ := card_pos.mp ((by decide : 0 < 25).trans_le hn')
  obtain ⟨y,hy⟩ := (mem_filter.mp hx).2
  obtain ⟨L,hL,⟨T⟩⟩ := D.loops ⟨(x,y),hy⟩
  have hl : 25 ≤ L := hn'.trans_eq T.length
  refine ⟨L,hL,hl,⟨⟨T.X,T.Y,T.injX,T.injY,?_,?_,?_,?_⟩⟩⟩
  · exact fun x y hx => T.coverX x y ((he _ _).mpr hx)
  · exact fun x y hx => T.coverY x y ((he _ _).mpr hx)
  · exact fun i j => (he _ _).symm.trans (T.zero i j)
  exact fun _ _ _ _ h₁ h₂ h₃ => T.strict (by omega) h₁ h₂ h₃


end RankCompetition.NR01.Gale.Flag
