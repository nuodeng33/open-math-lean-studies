module

public import RankCompetition.NR01.TransferReduce

/-! Handle vertices of the incompatibility graph which have at least
three neighbors or at most one neighbor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Conflicts

variable {I V : Type*} [DecidableEq I] {A : V → Finset I} {W : Finset V}
  {s D : Finset I} {g : Conflicts I} {i j : I}

lemma neighbors_two (hi : i ∈ s) (hd : (g.neighbors s i).card = 2) :
    ∃ j, i ≠ j ∧ g.neighbors s i = {i,j} := by
  obtain ⟨j,hj,hne⟩ := exists_mem_ne (show 1 < (g.neighbors s i).card by omega) i
  exact ⟨j,hne.symm,(eq_of_subset_of_card_le
    (insert_subset (g.neighbors_mem hi) (singleton_subset_iff.mpr hj)) (by simp [hd,hne.symm])).symm⟩

lemma pair_ge (hi : i ∈ s) (hj : j ∈ g.neighbors s i) (hne : i ≠ j) :
    2 ≤ (g.neighbors s i).card := by
  have he := card_le_card (show {i,j} ⊆ g.neighbors s i from
    insert_subset (g.neighbors_mem hi) (singleton_subset_iff.mpr hj))
  simpa [hne] using he

lemma Extra.high (h : g.Extra A W s D) (hr : Reversible A)
    (ih : g.Prior A s) (hd : 4 ≤ D.card)
    (hi : i ∈ s) (hn : 4 ≤ (g.neighbors s i).card) :
    4*W.card ≤ budget (s.card+1) := by
  have hb := h.branch hr ih hd hi (filter_subset (fun x => i ∈ A x) W)
    (fun _ hx => (mem_filter.mp hx).2) hn
  have hc := h.reject hr ih hi (filter_subset (fun x => i ∉ A x) W)
    (fun _ hx => (mem_filter.mp hx).2)
  exact (card_filter_add_card_filter_not (s := W) (fun x => i ∈ A x)) ▸
    large_arithmetic (hd.trans (card_le_card h.inside)) hb hc

lemma Extra.isolated (h : g.Extra A W s D) (hr : Reversible A)
    (ih : g.Prior A s) (hd : 4 ≤ D.card) (hi : i ∈ s)
    (hn : (g.neighbors s i).card ≤ 1) : 4*W.card ≤ budget (s.card+1) := by
  let U := W.filter fun x => i ∈ A x
  let Z := W.filter fun x => i ∉ A x
  have hw : U.card + Z.card = W.card := card_filter_add_card_filter_not (s := W) _
  have hm := hd.trans (card_le_card h.inside)
  have hp := h.branch hr ih hd hi (filter_subset (fun x => i ∈ A x) W)
    (fun _ hx => (mem_filter.mp hx).2) (card_pos.mpr ⟨i,g.neighbors_mem hi⟩)
  rw [show s.card-1+1=s.card by omega] at hp
  have hz (x) (hx : x ∈ Z) (j) (hj : j ∈ g.neighbors s i) : j ∉ A x := by
    have he : j = i := card_le_one.mp hn j hj i (g.neighbors_mem hi)
    rw [he]
    exact (mem_filter.mp hx).2
  have hu : 4*Z.card ≤ budget (s.card-4+1) := by
    by_cases hh : i ∈ D
    · exact budget_from_graph (h.missing_none hr hh (filter_subset _ _) hz
        (hd.trans (card_le_card subset_union_left)))
    have he : Z = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      rcases h.maximal _ (mem_filter.mp hx).1 i hi with ⟨j,hj,he⟩ | he
      · exact hz x hx j hj he
      exact hh he.1
    simp [he]
  rw [← hw,add_comm]
  exact large_arithmetic hm hu hp

lemma Extra.leaf (h : g.Extra A W s D) (hr : Reversible A)
    (ih : g.Prior A s) (hd : 4 ≤ D.card) (hi : i ∈ s) (hd' : i ∉ D)
    (hn : (g.neighbors s i).card = 2) : 4*W.card ≤ budget (s.card+1) := by
  obtain ⟨j,hne,he⟩ := neighbors_two hi hn
  have hk : j ∈ g.neighbors s i := by rw [he]; simp
  have hj := g.neighbors_sub _ _ hk
  have hw (x) (hx : x ∈ W.filter (fun x => i ∉ A x)) : j ∈ A x := by
    rcases h.maximal _ (mem_filter.mp hx).1 _ hi with ⟨k,hk,hv⟩|hv
    · rw [he] at hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact ((mem_filter.mp hx).2 hv).elim
      exact hv
    exact (hd' hv.1).elim
  rw [← card_filter_add_card_filter_not (s := W) (fun x => i ∈ A x)]
  exact pair_arithmetic (hd.trans (card_le_card h.inside))
    (h.branch hr ih hd hi (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2) hn.ge)
    (h.branch hr ih hd hj (filter_subset _ _) hw (pair_ge hj (neighbors_swap hi hk) hne.symm))

lemma Extra.special_leaf (h : g.Extra A W s D) (hr : Reversible A)
    (ih : g.Prior A s) (hd : 4 ≤ D.card) (hi : i ∈ D)
    (hn : (g.neighbors s i).card = 2)
    (hno : ∀ j ∈ g.neighbors s i, j ≠ i → j ∉ D)
    (hbig : ∀ j ∈ s, j ∉ D → 3 ≤ (g.neighbors s j).card) :
    4*W.card ≤ budget (s.card+1) := by
  have hi' := h.inside hi
  obtain ⟨j,hne,he⟩ := neighbors_two hi' hn
  have hk : j ∈ g.neighbors s i := by rw [he]; simp
  have hj := g.neighbors_sub _ _ hk
  have hj' := hno j hk hne.symm
  have hne' : 5 ≤ (D ∪ g.neighbors s i).card := by
    have hp := card_le_card (show insert j D ⊆ D ∪ g.neighbors s i from
      insert_subset (mem_union_right _ hk) subset_union_left)
    rw [card_insert_of_notMem hj'] at hp
    omega
  have hm := hne'.trans (card_le_card (union_subset h.inside (g.neighbors_sub s i)))
  let U := W.filter fun x => i ∉ A x
  let X := U.filter fun x => j ∈ A x
  let Y := U.filter fun x => j ∉ A x
  have hf (x) (hx : x ∈ Y) (l) (hl : l ∈ g.neighbors s i) : l ∉ A x := by
    rw [he] at hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact (mem_filter.mp (mem_filter.mp hx).1).2
    exact (mem_filter.mp hx).2
  have he' : 3 ≤ (insert i (g.neighbors s j)).card :=
    (hbig _ hj hj').trans (card_le_card (subset_insert _ _))
  have hl : X.card + Y.card = U.card := card_filter_add_card_filter_not (s := U) _
  have ht : (W.filter fun x => i ∈ A x).card + U.card = W.card :=
    card_filter_add_card_filter_not (s := W) _
  rw [← ht,← hl]
  exact two_arithmetic hm
    (h.branch hr ih hd hi' (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2) hn.ge)
    (h.missing_one hr hi ((filter_subset _ _).trans (filter_subset _ _))
      (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2) (fun _ hx => (mem_filter.mp hx).2) he')
    (h.missing_none hr hi ((filter_subset _ _).trans (filter_subset _ _)) hf hne')

end RankCompetition.NR01.Transfer.Conflicts
