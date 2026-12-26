module

public import RankCompetition.NR01.TransferEdges

/-! The remaining graph is a union of cycles. At an exceptional
label in a cycle longer than three, conditioning on its absence forces
one of the next two labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Conflicts

variable {I V : Type*} [DecidableEq I] {A : V → Finset I} {W : Finset V}
  {s D : Finset I} {g : Conflicts I} {i j : I}

lemma up_to_three (h : (g.neighbors s i).card = 3) (hi : i ∈ s)
    (hj : j ∈ g.neighbors s i) (hne : j ≠ i) :
    ∃ z, z ≠ i ∧ z ≠ j ∧ g.neighbors s i = {i,j,z} := by
  obtain ⟨u,w,hiu,hiw,huw,he⟩ := pair_of_three hi h
  rw [he] at hj
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with h₀|rfl|rfl
  · contradiction
  · exact ⟨w,hiw.symm,huw.symm,he⟩
  exact ⟨u,hiu.symm,huw,by rw [he]; ext; simp; tauto⟩

def Apart (g : Conflicts I) (s D : Finset I) :=
  ∀ i ∈ D, ∀ j ∈ g.neighbors s i, j ≠ i → j ∉ D

lemma Extra.triangles (h : g.Extra A W s D) (ha : g.Apart s D)
    (hs : ∀ i ∈ D, g.settled s i) : g.State A W s := by
  refine ⟨h.fixed,h.free,?_⟩
  intro x hx i hi
  rcases h.maximal x hx i hi with he|⟨hid,_⟩
  · exact he
  obtain ⟨j,hj,hne⟩ := exists_mem_ne
    (show 1 < (g.neighbors s i).card by rw [(hs i hid).1];decide) i
  have hjd := ha _ hid _ hj hne
  have hu := (h.maximal x hx j (g.neighbors_sub _ _ hj)).resolve_right (fun e => hjd e.1)
  rw [(hs i hid).2 j hj] at hu
  exact hu

lemma Extra.cycle (h : g.Extra A W s D) (hr : Reversible A)
    (ih : g.Prior A s) (hd : 4 ≤ D.card)
    (ha : g.Apart s D) (hc : ∀ k ∈ s, (g.neighbors s k).card = 3)
    (hi : i ∈ D) (hn : ¬g.settled s i) : 4*W.card ≤ budget (s.card+1) := by
  have hi' := h.inside hi
  obtain ⟨u,w,h₁,_,_,he⟩ := pair_of_three hi' (hc _ hi')
  have hu : u ∈ g.neighbors s i := by rw [he];simp
  have hw : w ∈ g.neighbors s i := by rw [he];simp
  have hus := g.neighbors_sub _ _ hu
  have hws := g.neighbors_sub _ _ hw
  have hud := ha _ hi _ hu h₁.symm
  have hno : u ∉ g.near w := fun he' =>
    hn (closed_triangle hi' he (hc _ hi') (hc _ hus) (hc _ hws) he')
  obtain ⟨z,hzu,hzi,hz⟩ := up_to_three (hc _ hus) hus (neighbors_swap hi' hu) h₁
  have hz' : z ∈ g.neighbors s u := by rw [hz]; simp
  have hzs := g.neighbors_sub _ _ hz'
  have hni : i ∉ g.neighbors s z := by
    intro hin
    have hm := neighbors_swap hzs hin
    rw [he] at hm
    simp only [mem_insert,mem_singleton] at hm
    have ht := (hm.resolve_left hzi).resolve_left hzu
    subst z
    exact hno (g.symm (mem_inter.mp hz').1)
  let U := W.filter fun x => i ∉ A x
  let B := U.filter fun x => u ∈ A x
  let C := U.filter fun x => u ∉ A x
  have hf (x) (hx : x ∈ C) : z ∈ A x := by
    have hne := (mem_filter.mp hx).2
    obtain ⟨hx',hn'⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨j,hj,hj'⟩ := (h.maximal x hx' u hus).resolve_right (fun e => hud e.1)
    rw [hz] at hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;> first | contradiction | exact hj'
  have hs : 3 ≤ (insert i (g.neighbors s u)).card :=
    (hc _ hus).ge.trans (card_le_card (subset_insert _ _))
  have ht : 4 ≤ (insert i (g.neighbors s z)).card := by
    rw [card_insert_of_notMem hni,hc z hzs]
  have hl : B.card+C.card = U.card := card_filter_add_card_filter_not (s := U) _
  have hb : (W.filter fun x => i ∈ A x).card + U.card = W.card :=
    card_filter_add_card_filter_not (s := W) _
  rw [← hb,← hl]
  exact three_arithmetic (hd.trans (card_le_card h.inside))
    (h.branch hr ih hd hi' (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2) (hc _ hi').ge)
    (h.missing_one hr hi ((filter_subset _ _).trans (filter_subset _ _))
      (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2) (fun _ hx => (mem_filter.mp hx).2) hs)
    (h.missing_one hr hi ((filter_subset _ _).trans (filter_subset _ _))
      (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2) hf ht)

theorem Extra.step (h : g.Extra A W s D) (hr : Reversible A)
    (ih : g.Prior A s) : 4*W.card ≤ budget (s.card+1) := by
  by_cases ht : D.card = 3
  · exact h.triple hr ht
  have hd : 4 ≤ D.card := by have := h.big;omega
  by_cases ha : g.Apart s D
  · by_cases hb : ∃ i ∈ s, 4 ≤ (g.neighbors s i).card
    · obtain ⟨i,hi,h₄⟩ := hb
      exact h.high hr ih hd hi h₄
    by_cases hd₀ : ∃ i ∈ s, (g.neighbors s i).card ≤ 1
    · obtain ⟨i,hi,h₀⟩ := hd₀
      exact h.isolated hr ih hd hi h₀
    by_cases h₂ : ∃ i ∈ s, i ∉ D ∧ (g.neighbors s i).card = 2
    · obtain ⟨i,hi,hD,h₀⟩ := h₂
      exact h.leaf hr ih hd hi hD h₀
    have hm (k) (hk : k ∈ s) (hu : k ∉ D) : 3 ≤ (g.neighbors s k).card := by
      have h₁ : ¬(g.neighbors s k).card ≤ 1 := fun he => hd₀ ⟨k,hk,he⟩
      have h₃ : (g.neighbors s k).card ≠ 2 := fun he => h₂ ⟨k,hk,hu,he⟩
      omega
    by_cases h₂' : ∃ i ∈ D, (g.neighbors s i).card = 2
    · obtain ⟨i,hi,h₀⟩ := h₂'
      exact h.special_leaf hr ih hd hi h₀ (ha i hi) hm
    have hc (k) (hk : k ∈ s) : (g.neighbors s k).card = 3 := by
      have h₁ : ¬(g.neighbors s k).card ≤ 1 := fun he => hd₀ ⟨k,hk,he⟩
      have h₄ : ¬4 ≤ (g.neighbors s k).card := fun he => hb ⟨k,hk,he⟩
      by_cases he : k ∈ D
      · have h₃ : (g.neighbors s k).card ≠ 2 := fun he' => h₂' ⟨k,he,he'⟩
        omega
      have := hm k hk he
      omega
    by_cases hs : ∀ i ∈ D, g.settled s i
    · exact budget_from_graph ((h.triangles ha hs).bound hr)
    push Not at hs
    obtain ⟨i,hi,hs⟩ := hs
    exact h.cycle hr ih hd ha hc hi hs
  unfold Apart at ha
  push Not at ha
  obtain ⟨p,hp,q,hq,hne,hu⟩ := ha
  exact budget_from_graph
    ((h.graph hp hu (Ne.symm hne) (mem_inter.mp hq).1).bound hr)

theorem Extra.bound (h : g.Extra A W s D) (hr : Reversible A) :
    4*W.card ≤ budget (s.card+1) := by
  suffices hh : ∀ m : ℕ, ∀ (U : Finset V) (t E : Finset I), t.card = m →
      g.Extra A U t E → 4*U.card ≤ budget (t.card+1) from hh _ W s D rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U t E he hs
    exact hs.step hr (fun X B F hlt h' => ih B.card (hlt.trans_eq he) X B F rfl h')

end RankCompetition.NR01.Transfer.Conflicts
