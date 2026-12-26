module

public import RankCompetition.NR01.ShadowDensity

/-!
# Clean edges under pair coverage
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Restricted

variable {r d : ℕ} [NeZero n] (F : Restricted n r d) {i j a b x y : Fin n} {s t : Fin r}


variable {e : Fin n} {U : Finset (Fin r)}

def PairWide : Prop := ∀ e, 3 ≤ (univ.filter fun s => 0 < F.massRow e s).card

theorem two_only (h : F.Clean U e) (hl : ¬ F.Turn e) (hr : ¬ F.Turn (e+1))
    (hi : i ∈ F.block U) : i = e ∨ i = e+1 := by
  have ha : e-1 ∉ F.block U := fun h' => hl ⟨U,h.size,h',h.first,h.second⟩
  have hb : e+1+1 ∉ F.block U :=
    fun h' => hr ⟨U,h.size,by rw [add_sub_cancel_right]; exact h.first,h.second,h'⟩
  have he (x y : Fin n) (h' : (x-(e-1)).val = (y-(e-1)).val) : x = y :=
    sub_left_inj.mp (Fin.ext h')
  obtain ⟨h1,h2⟩ := dist_step F.size (e-1)
  rw [sub_add_cancel] at h1 h2
  have hs : Stretch (F.block U) (e-1) (e+1) := by
    refine ⟨ha,hb,?_,h2.ge⟩
    intro x hx hx'
    rcases show (x-(e-1)).val = 1 ∨ (x-(e-1)).val = 2 by omega with h'|h'
    · rw [he _ _ (h'.trans h1.symm)]
      exact h.first
    rw [he _ _ (h'.trans h2.symm)]
    exact h.second
  have := F.inside h hs hi
  rcases show (i-(e-1)).val = 1 ∨ (i-(e-1)).val = 2 by omega with h'|h'
  · exact Or.inl (he _ _ (h'.trans h1.symm))
  exact Or.inr (he _ _ (h'.trans h2.symm))

theorem edge_turn (hw : F.PairWide) (hx : e ∉ F.X) (hy : e+1 ∉ F.X) :
    F.Turn e ∨ F.Turn (e+1) := by
  by_contra! hn
  obtain ⟨U,hu,h₁,h₂⟩ := F.edge_set e
  have hc : F.Clean U e := ⟨hu,h₁,h₂,hx,hy⟩
  obtain ⟨p,_,_,hp⟩ := F.missing hu h₁
  obtain ⟨q,_,_,hq⟩ := F.missing hu h₂
  have hsub : (univ.filter fun s => 0 < F.massRow e s) ⊆ ({p,q} : Finset _) := by
    intro k hk
    have hpos := (mem_filter.mp hk).2
    by_contra h
    have hmem : k ∈ U := Classical.byContradiction fun h' => hpos.ne' (F.trace_supported h₁ h₂ h')
    rw [mem_insert,mem_singleton,not_or] at h
    apply hpos.not_ge
    apply F.trace_fixed h₁ h₂ hx hy
    refine ⟨hu,?_⟩
    intro i hi
    rcases F.two_only hc hn.1 hn.2 hi with rfl|rfl
    · rw [hp]
      exact mem_erase.mpr ⟨h.1,hmem⟩
    rw [hq]
    exact mem_erase.mpr ⟨h.2,hmem⟩
  have hle := (hw e).trans (card_le_card hsub)
  have := card_insert_le p ({q} : Finset _)
  rw [card_singleton] at this
  omega

theorem turn_back (h : F.Turn (i+1)) : F.dual.dual.Turn i := by
  obtain ⟨U,hu,hp,hi,hn⟩ := h
  rw [add_sub_cancel_right] at hp
  have he : r+1-(r+1-d) = d := by have := F.dim;omega
  refine ⟨U,by rw [he];exact hu,?_,F.dual.dual.mem_block.mpr (F.mem_block.mp hi),
    F.dual.dual.mem_block.mpr (F.mem_block.mp hn)⟩
  rw [F.dual.dual.mem_block]
  change F.A (i-1+1) ⊆ U
  rw [sub_add_cancel]
  exact F.mem_block.mp hp
end Restricted

end RankCompetition.NR01.Odd.Cubic
