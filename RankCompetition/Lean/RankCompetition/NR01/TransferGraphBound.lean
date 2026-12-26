module

public import RankCompetition.NR01.TransferGraphPeel
public import RankCompetition.NR01.TransferGraphBase

/-! Maximal independent masks need no global coloring. Isolated triangles
are settled by the order argument and every other branch is controlled
by the decrease in the number of available labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Conflicts

variable {I V : Type*} [DecidableEq I] {A : V → Finset I}
  {W : Finset V} {s : Finset I} {g : Conflicts I} {i : I}

lemma State.three (h : g.State A W s) (ih : g.Smaller A s) (hi : i ∈ s)
    (ht : ¬g.settled s i)
    (hmin : ∀ j ∈ g.neighbors s i, (g.neighbors s i).card ≤ (g.neighbors s j).card)
    (hne : (g.neighbors s i).card = 3) :
    3*W.card ≤ budget s.card := by
  obtain ⟨u,w,hiu,_,_,he⟩ := pair_of_three hi hne
  have hu : u ∈ g.neighbors s i := by rw [he];simp
  have hw : w ∈ g.neighbors s i := by rw [he];simp
  have hu' := hmin u hu
  have hw' := hmin w hw
  have hus := g.neighbors_sub _ _ hu
  have hws := g.neighbors_sub _ _ hw
  have bv := h.branch ih hi hne.ge
  have bu := h.branch ih hus (hne.ge.trans hu')
  have bw := h.branch ih hws (hne.ge.trans hw')
  have bc := h.three_cover hi he
  by_cases zu : 4 ≤ (g.neighbors s u).card
  · have h₁ := h.branch ih hus zu
    have h₂ := budget_three (zu.trans (card_le_card (g.neighbors_sub _ _)))
    omega
  by_cases zw : 4 ≤ (g.neighbors s w).card
  · have h₁ := h.branch ih hws zw
    have h₂ := budget_three (zw.trans (card_le_card (g.neighbors_sub _ _)))
    omega
  have hu₃ : (g.neighbors s u).card = 3 := by omega
  have hw₃ : (g.neighbors s w).card = 3 := by omega
  have hno : u ∉ g.near w := fun hh => ht (closed_triangle hi he hne hu₃ hw₃ hh)
  obtain ⟨h₄,Z,hz,hc⟩ := h.third_small ih hi hus hws he hiu hu₃ hw₃ hno
  have h₂ := budget_three h₄
  omega

theorem State.bound (h : g.State A W s) (hr : Reversible A) :
    3*W.card ≤ budget s.card := by
  suffices hh : ∀ m : ℕ, ∀ (U : Finset V) (t : Finset I), t.card = m →
      g.State A U t → 3*U.card ≤ budget t.card from hh _ W s rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U t he hs
    have hsmall : g.Smaller A t := by
      intro U' t' hlt h'
      exact ih t'.card (hlt.trans_eq he) U' t' rfl h'
    by_cases h₀ : ∀ i ∈ t, g.settled t i
    · exact hs.base hr h₀
    push Not at h₀
    let B := t.filter fun i => ¬g.settled t i
    have hb : B.Nonempty := by
      obtain ⟨j,hj,hh⟩ := h₀
      exact ⟨j,mem_filter.mpr ⟨hj,hh⟩⟩
    obtain ⟨j,hj,hm⟩ := B.exists_min_image (fun k => (g.neighbors t k).card) hb
    obtain ⟨hj,hn⟩ := mem_filter.mp hj
    have hmin (k) (hk : k ∈ g.neighbors t j) :
        (g.neighbors t j).card ≤ (g.neighbors t k).card := by
      apply hm
      exact mem_filter.mpr ⟨g.neighbors_sub _ _ hk,fun e => hn (settled_move hj hk e)⟩
    by_cases ht : (g.neighbors t j).card = 3
    · exact hs.three hsmall hj hn hmin ht
    exact hs.ordinary hsmall hj hmin ht

end RankCompetition.NR01.Transfer.Conflicts
