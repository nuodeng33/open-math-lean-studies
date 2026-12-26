module

public import RankCompetition.NR01.TransferFlagBranches
public import RankCompetition.NR01.TransferFlagCost

/-! Maximal independent sets with one forbidden triple have the
conjectured even and odd capacities under the two orderings. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Conflicts

variable {I V : Type*} [DecidableEq I] [Fintype I] [Fintype V] {A : V → Finset I}
  {g : Conflicts I} {D : Finset I} {i j : I}

omit [Fintype I] [Fintype V] in
lemma Almost.cost_size (h : g.Almost A D) :
    3 ≤ D.card ∧ 3 ≤ (D.biUnion g.near).card := by
  have he : D ⊆ D.biUnion g.near :=
    fun k hk => mem_biUnion.mpr ⟨k,hk,g.refl k⟩
  exact ⟨h.three.ge,h.three.ge.trans (card_le_card he)⟩

lemma Almost.high (h : g.Almost A D) (hr : Reversible A)
    (hi : i ∈ D) (hn : 3 ≤ (g.near i).card) :
    Fintype.card V ≤ budget (Fintype.card I-3) := by
  let U := univ.filter fun x => i ∈ A x
  let W := univ.filter fun x => i ∉ A x
  have he : W.card + U.card = Fintype.card V := by
    rw [add_comm]
    simpa [U,W] using card_filter_add_card_filter_not
      (s := (univ : Finset V)) (fun x => i ∈ A x)
  rw [← he]
  exact budget_split (h.cost_size.1.trans (card_le_univ D))
    (h.bound_out hr hi (fun _ hx => (mem_filter.mp hx).2))
    (h.bound_in hr hi (fun _ hx => (mem_filter.mp hx).2) hn)

lemma Almost.isolated (h : g.Almost A D) (hr : Reversible A)
    (hi : i ∈ D) (hn : (g.near i).card ≤ 1) :
    Fintype.card V ≤ budget (Fintype.card I-3) := by
  let U := univ.filter fun x => i ∈ A x
  let W := univ.filter fun x => i ∉ A x
  have he : U.card + W.card = Fintype.card V := by
    simpa [U,W] using card_filter_add_card_filter_not
      (s := (univ : Finset V)) (fun x => i ∈ A x)
  have hw (x) (hx : x ∈ W) (j) (hj : j ∈ g.near i) : j ∉ A x := by
    have hu : j = i := card_le_one.mp hn j hj i (g.refl i)
    rw [hu]
    exact (mem_filter.mp hx).2
  rw [← he]
  exact budget_split (h.cost_size.1.trans (card_le_univ D))
    (h.bound_in hr hi (fun _ hx => (mem_filter.mp hx).2) (card_pos.mpr ⟨i,g.refl i⟩))
    ((h.bound_none hr hi hw).trans (budget_mono (Nat.sub_le_sub_left h.cost_size.2 _)))

lemma Almost.low (h : g.Almost A D) (hr : Reversible A)
    (hi : i ∈ D) (hj : j ∉ D) (hn : g.near i = {i,j})
    (hconn : ∀ k ∈ D, ∃ l ∈ g.near k, l ∉ D) :
    Fintype.card V ≤ budget (Fintype.card I-3) := by
  let U := univ.filter fun x => i ∈ A x
  let W := univ.filter fun x => i ∉ A x
  let X := W.filter fun x => j ∈ A x
  let Y := W.filter fun x => j ∉ A x
  have he : U.card + W.card = Fintype.card V := by
    simpa [U,W] using card_filter_add_card_filter_not
      (s := (univ : Finset V)) (fun x => i ∈ A x)
  have hx : X.card + Y.card = W.card :=
    card_filter_add_card_filter_not (s := W) (fun x => j ∈ A x)
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  have hni : i ∈ g.near j := g.symm (by rw [hn];simp)
  have hp := h.bound_in (W := U) hr hi (fun _ hx => (mem_filter.mp hx).2)
    (show 2 ≤ (g.near i).card by simp [hn,hij])
  have ha : insert j D ⊆ D.biUnion g.near := by
    apply insert_subset
    · exact mem_biUnion.mpr ⟨i,hi,by rw [hn]; simp⟩
    exact fun k hk => mem_biUnion.mpr ⟨k,hk,g.refl k⟩
  have hd : 4 ≤ (D.biUnion g.near).card := by
    have ht := card_le_card ha
    rw [card_insert_of_notMem hj,h.three] at ht
    exact ht
  have hm := hd.trans (card_le_univ _)
  rw [← he]
  by_cases hl : (g.near j).card ≤ 2
  · have hw (x) (hx : x ∈ W) : j ∈ A x := by
      have hu : {i,j} = g.near j := eq_of_subset_of_card_le
        (insert_subset hni (singleton_subset_iff.mpr (g.refl _))) (by simp [hij]; exact hl)
      rcases h.maximal x j with ⟨k,hk,hxk⟩ | hd
      · rw [← hu] at hk
        simp only [mem_insert,mem_singleton] at hk
        rcases hk with rfl|rfl
        · exact ((mem_filter.mp hx).2 hxk).elim
        exact hxk
      exact (hj hd.1).elim
    have hb : 2 ≤ (g.near j).card := by
      have hs := card_le_card (show {i,j} ⊆ g.near j from
        insert_subset hni (singleton_subset_iff.mpr (g.refl _)))
      simpa [hij] using hs
    exact budget_pair (by omega) hp
      (h.bound_alt hr hi (fun _ hx => (mem_filter.mp hx).2) hw hb)
  have hx' (x) (hx : x ∈ X) : i ∉ A x := (mem_filter.mp (mem_filter.mp hx).1).2
  have hj' (x) (hx : x ∈ X) : j ∈ A x := (mem_filter.mp hx).2
  have hy (x) (hx : x ∈ Y) (k) (hk : k ∈ g.near i) : k ∉ A x := by
    rw [hn] at hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact (mem_filter.mp (mem_filter.mp hx).1).2
    exact (mem_filter.mp hx).2
  rw [← hx]
  by_cases hz : 4 ≤ (g.near j).card
  · exact budget_triple_four hm hp (h.bound_alt hr hi hx' hj' hz)
      ((h.bound_none hr hi hy).trans (budget_mono (Nat.sub_le_sub_left hd _)))
  have hd' : 5 ≤ (D.biUnion g.near).card := by
    by_contra! hlt
    have ht := eq_of_subset_of_card_le ha (by rw [card_insert_of_notMem hj,h.three]; omega)
    have hs : insert j D ⊆ g.near j := by
      apply insert_subset (g.refl j)
      intro k hk
      obtain ⟨l,hl,hD⟩ := hconn _ hk
      have he' : l ∈ insert j D := ht.symm ▸ mem_biUnion.mpr ⟨k,hk,hl⟩
      have hlj := (mem_insert.mp he').resolve_right hD
      subst l
      exact g.symm hl
    have hb := card_le_card hs
    rw [card_insert_of_notMem hj,h.three] at hb
    omega
  exact budget_triple_five (hd'.trans (card_le_univ _)) hp
    (h.bound_alt hr hi hx' hj' (by omega))
    ((h.bound_none hr hi hy).trans (budget_mono (Nat.sub_le_sub_left hd' _)))

theorem Almost.count (h : g.Almost A D) (hr : Reversible A) :
    8 * Fintype.card V ^ 2 ≤ (8+Fintype.card I%2) * 2^(Fintype.card I) := by
  by_cases he : ∃ p ∈ D, ∃ q ∈ D, p ≠ q ∧ q ∈ g.near p
  · obtain ⟨p,hp,q,hq,hne,he⟩ := he
    have hb := budget_limit ((h.internal hp hq hne he).bound hr)
    rw [card_univ,card_univ] at hb
    exact Nat.mul_le_mul (by omega) hb
  apply budget_odd_allowance (h.cost_size.1.trans (card_le_univ _))
  by_cases hhi : ∃ i ∈ D, 3 ≤ (g.near i).card
  · obtain ⟨i,hi,hh⟩ := hhi
    exact h.high hr hi hh
  by_cases hlo : ∃ i ∈ D, (g.near i).card ≤ 1
  · obtain ⟨i,hi,hh⟩ := hlo
    exact h.isolated hr hi hh
  have hu (i) (hi : i ∈ D) : ∃ j, j ∉ D ∧ g.near i = {i,j} := by
    have hh : (g.near i).card = 2 := by
      have h₁ : ¬3 ≤ (g.near i).card := fun h => hhi ⟨i,hi,h⟩
      have h₂ : ¬(g.near i).card ≤ 1 := fun h => hlo ⟨i,hi,h⟩
      omega
    obtain ⟨j,hj,hij⟩ := exists_mem_ne (show 1 < (g.near i).card by omega) i
    refine ⟨j,fun hj' => he ⟨i,hi,j,hj',hij.symm,hj⟩,?_⟩
    exact (eq_of_subset_of_card_le
      (insert_subset (g.refl i) (singleton_subset_iff.mpr hj))
      (by simp [hh,hij.symm])).symm
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < D.card by rw [h.three];decide)
  obtain ⟨j,hj,hn⟩ := hu i hi
  apply h.low hr hi hj hn
  intro k hk
  obtain ⟨l,hl,hh⟩ := hu k hk
  exact ⟨l,by rw [hh];simp,hl⟩

end RankCompetition.NR01.Transfer.Conflicts
