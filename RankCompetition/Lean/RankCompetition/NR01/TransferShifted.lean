module

public import RankCompetition.NR01.TransferMaximal

/-! A version of the closed-neighborhood induction with an arbitrary
estimate at the leaves and the parity allowance for odd budgets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Conflicts

variable {I V : Type*} [DecidableEq I] {A : V → Finset I}
  {W : Finset V} {s : Finset I} {g : Conflicts I} {i : I}

def Reduced (g : Conflicts I) (A : V → Finset I) (s : Finset I) :=
  ∀ (W' : Finset V) (s' : Finset I), s'.card < s.card → g.State A W' s' →
    4*W'.card ≤ budget (s'.card+1)

lemma State.reduced_branch (h : g.State A W s) (ih : g.Reduced A s) (hi : i ∈ s) {d : ℕ}
    (hd : d ≤ (g.neighbors s i).card) :
    4*(restrictVertices A W i).card ≤ budget (s.card+1-d) := by
  have hp := ih _ _ (g.drop_lt hi) (h.cut i)
  rw [drop_card] at hp
  exact hp.trans (budget_mono (by have := card_le_card (g.neighbors_sub s i);omega))

lemma State.reduced_ordinary (h : g.State A W s) (ih : g.Reduced A s) (hi : i ∈ s)
    (hmin : ∀ j ∈ g.neighbors s i, (g.neighbors s i).card ≤ (g.neighbors s j).card)
    (hne : (g.neighbors s i).card ≠ 3) :
    4*W.card ≤ budget (s.card+1) := by
  let B := g.neighbors s i
  have hsub : W ⊆ B.biUnion (restrictVertices A W) := by
    intro x hx
    obtain ⟨j,hj,he⟩ := h.maximal x hx _ hi
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hx,he⟩⟩
  have hm (j) (hj : j ∈ B) : 4*(restrictVertices A W j).card ≤ budget (s.card+1-B.card) :=
    h.reduced_branch ih (g.neighbors_sub _ _ hj) (hmin _ hj)
  calc
    _ ≤ 4 * ∑ j ∈ B, (restrictVertices A W j).card :=
      Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ j ∈ B, 4*(restrictVertices A W j).card := mul_sum ..
    _ ≤ ∑ _ ∈ B, budget (s.card+1-B.card) := sum_le_sum hm
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact budget_branch ((card_le_card (g.neighbors_sub _ _)).trans (Nat.le_succ _)) hne

lemma State.reduced_third (h : g.State A W s) (ih : g.Reduced A s) (hi : i ∈ s)
    {u w : I} (hu : u ∈ s) (_hw : w ∈ s)
    (he : g.neighbors s i = {i,u,w}) (hne : i ≠ u)
    (hu' : (g.neighbors s u).card = 3) (hw' : (g.neighbors s w).card = 3)
    (ha : u ∉ g.near w) :
    4 ≤ s.card ∧ ∃ Z : Finset V, 4*Z.card ≤ budget (s.card+1-4) ∧
      W.card ≤ (restrictVertices A W i).card + (restrictVertices A W u).card + Z.card := by
  have hiu := neighbors_swap hi (show u ∈ g.neighbors s i by rw [he];simp)
  have hz : ∃ z, z ≠ i ∧ z ≠ u ∧ g.neighbors s u = {i,u,z} := by
    obtain ⟨p,q,hp,hq,hpq,hT⟩ := pair_of_three hu hu'
    rw [hT] at hiu
    simp only [mem_insert,mem_singleton] at hiu
    rcases hiu with h₀|rfl|rfl
    · contradiction
    · exact ⟨q,hpq.symm,hq.symm,by rw [hT];ext;simp;tauto⟩
    exact ⟨p,hpq,hp.symm,by rw [hT];ext;simp;tauto⟩
  obtain ⟨z,_,_,hz⟩ := hz
  have hz' : z ∈ g.neighbors s u := by rw [hz];simp
  have h₀ : u ∈ s \ g.near w := mem_sdiff.mpr ⟨hu,ha⟩
  have h₁ := card_pos.mpr (show (s \ g.near w).Nonempty from ⟨u,h₀⟩)
  rw [drop_card,hw'] at h₁
  let Z := restrictVertices A (restrictVertices A W w) z
  refine ⟨by omega,Z,?_,?_⟩
  · have hsub : (s \ g.near w) \ g.near z ⊂ s \ g.near w := by
      refine ssubset_iff_of_subset sdiff_subset |>.mpr ⟨u,h₀,?_⟩
      exact fun he' => (mem_sdiff.mp he').2 (g.symm (mem_inter.mp hz').1)
    have hl := card_lt_card hsub
    rw [drop_card g s w,hw'] at hl
    exact (ih _ _ (by omega : ((s \ g.near w) \ g.near z).card < s.card)
      ((h.cut w).cut z)).trans (budget_mono (by omega))
  · apply cover_three
    intro x hx
    by_cases hh : i ∈ A x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hh⟩))
    by_cases hk : u ∈ A x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hk⟩))
    have hmem (k) (hks : k ∈ s) (l : I) (hl : g.neighbors s k = {i,u,l}) :
        l ∈ A x := by
      obtain ⟨j,hj,hxj⟩ := h.maximal x hx k hks
      rw [hl] at hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> first | contradiction | exact hxj
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hmem i hi w he⟩,
      hmem u hu z hz⟩)

lemma State.reduced_three (h : g.State A W s) (ih : g.Reduced A s) (hi : i ∈ s)
    (ht : ¬g.settled s i)
    (hmin : ∀ j ∈ g.neighbors s i, (g.neighbors s i).card ≤ (g.neighbors s j).card)
    (hne : (g.neighbors s i).card = 3) :
    4*W.card ≤ budget (s.card+1) := by
  obtain ⟨u,w,hiu,_,_,he⟩ := pair_of_three hi hne
  have hu : u ∈ g.neighbors s i := by rw [he];simp
  have hw : w ∈ g.neighbors s i := by rw [he];simp
  have hu' := hmin u hu
  have hw' := hmin w hw
  have hus := g.neighbors_sub _ _ hu
  have hws := g.neighbors_sub _ _ hw
  have bv := h.reduced_branch ih hi hne.ge
  have bu := h.reduced_branch ih hus (hne.ge.trans hu')
  have bw := h.reduced_branch ih hws (hne.ge.trans hw')
  have bc := h.three_cover hi he
  by_cases zu : 4 ≤ (g.neighbors s u).card
  · have h₁ := h.reduced_branch ih hus zu
    have h₂ := budget_three (n := s.card+1) ((zu.trans (card_le_card (g.neighbors_sub _ _))).trans (Nat.le_succ _))
    omega
  by_cases zw : 4 ≤ (g.neighbors s w).card
  · have h₁ := h.reduced_branch ih hws zw
    have h₂ := budget_three (n := s.card+1) ((zw.trans (card_le_card (g.neighbors_sub _ _))).trans (Nat.le_succ _))
    omega
  have hu₃ : (g.neighbors s u).card = 3 := by omega
  have hw₃ : (g.neighbors s w).card = 3 := by omega
  have hno : u ∉ g.near w := fun hh => ht (closed_triangle hi he hne hu₃ hw₃ hh)
  obtain ⟨h₄,Z,hz,hc⟩ := h.reduced_third ih hi hus hws he hiu hu₃ hw₃ hno
  have h₂ := budget_three (n := s.card+1) (h₄.trans (Nat.le_succ _))
  omega

theorem State.shifted (h : g.State A W s)
    (base : ∀ (U : Finset V) (t : Finset I), g.State A U t →
      (∀ i ∈ t, g.settled t i) → 4*U.card ≤ budget (t.card+1)) :
    4*W.card ≤ budget (s.card+1) := by
  suffices hh : ∀ m : ℕ, ∀ (U : Finset V) (t : Finset I), t.card = m →
      g.State A U t → 4*U.card ≤ budget (t.card+1) from hh _ W s rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U t he hs
    have hsmall : g.Reduced A t := by
      intro U' t' hlt h'
      exact ih t'.card (hlt.trans_eq he) U' t' rfl h'
    by_cases h₀ : ∀ i ∈ t, g.settled t i
    · exact base U t hs h₀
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
    · exact hs.reduced_three hsmall hj hn hmin ht
    exact hs.reduced_ordinary hsmall hj hmin ht

end RankCompetition.NR01.Transfer.Conflicts
