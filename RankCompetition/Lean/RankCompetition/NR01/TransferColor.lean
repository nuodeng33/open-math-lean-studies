module

public import RankCompetition.NR01.TransferBlocks

/-! A coloring test on the selected masks only. Three-label colors are
the only singleton blocks for which naive multiplication of the choices
is too expensive. They are the coordinates varied in the two orderings. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {I V : Type*} [DecidableEq I] [Fintype I] [Fintype V] {A : V → Finset I}
  {S : Finset (Finset I)} {B T D : Finset I}

lemma square_le_pow {m : ℕ} (h : m ≠ 3) : m^2 ≤ 2^m := by
  by_cases hb : m < 4
  · interval_cases m <;> norm_num at *
  have he : 4 ≤ m := by omega
  clear h hb
  induction m, he using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ (2:ℕ) n]
    nlinarith

omit [Fintype I] in
lemma erase_partial (h : ∀ x, (A x ∩ B).card = 1) :
    (restriction (codes A T) B).card ≤ B.card + 1 := by
  have hs : restriction (codes A T) B ⊆ insert ∅ (B.powersetCard 1) := by
    intro s hs
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hu
    have hle := card_le_card (inter_subset_inter ((mem_erasures.mp hx).2) (Subset.refl B))
    rw [h x] at hle
    rcases Nat.eq_zero_or_pos (u ∩ B).card with hd | hd
    · exact mem_insert.mpr (Or.inl (card_eq_zero.mp hd))
    exact mem_insert.mpr (Or.inr (mem_powersetCard.mpr ⟨inter_subset_right, by omega⟩))
  simpa using (card_le_card hs).trans (card_insert_le _ _)

omit [Fintype I] in
lemma erase_fixed (hd : Disjoint B T) {k : ℕ} (h : ∀ x, (A x ∩ B).card = k) :
    (restriction (codes A T) B).card ≤ B.card.choose k := by
  rw [← card_powersetCard]
  apply card_le_card
  intro s hs
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hu
  obtain ⟨hl,hr⟩ := mem_erasures.mp hx
  have he : u ∩ B = A x ∩ B := by
    apply Subset.antisymm (inter_subset_inter hr (Subset.refl _))
    intro i hi
    obtain ⟨hi,hb⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨hl (mem_sdiff.mpr ⟨hi,disjoint_left.mp hd hb⟩),hb⟩
  exact mem_powersetCard.mpr ⟨inter_subset_right,he ▸ h x⟩

def triples (S : Finset (Finset I)) :=
  (S.filter (fun B => B.card = 3)).biUnion id

def tripleDim (B : Finset I) : ℕ := if B.card = 3 then 1 else 0

lemma triple_or_fixed (hs : Partition S) (hb : B ∈ S) :
    (B.card = 3 ∧ B ⊆ triples S) ∨ (B.card ≠ 3 ∧ Disjoint B (triples S)) := by
  by_cases h : B.card = 3
  · exact Or.inl ⟨h,fun _ hi => mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hb,h⟩,hi⟩⟩
  right
  refine ⟨h,disjoint_left.mpr ?_⟩
  intro i hi hu
  obtain ⟨u,hu,he⟩ := mem_biUnion.mp hu
  obtain ⟨hu,h₃⟩ := mem_filter.mp hu
  exact disjoint_left.mp (hs.2 hb hu (by rintro rfl; contradiction)) hi he

omit [Fintype I] in
lemma singleton_capacity {t : Finset I} (h : ∀ x, (A x ∩ B).card = 1)
    (he : (B.card = 3 ∧ B ⊆ t) ∨ (B.card ≠ 3 ∧ Disjoint B t)) :
    (∀ x, (A x ∩ t ∩ B).card = tripleDim B) ∧
    (restriction (codes A t) B).card ^ 2 ≤ 2^(B.card + tripleDim B) := by
  rcases he with ⟨h₃,hsub⟩ | ⟨h₃,hd⟩
  · constructor
    · intro x
      rw [inter_assoc, inter_eq_right.mpr hsub,h]
      simp [tripleDim,h₃]
    exact (Nat.pow_le_pow_left (erase_partial h) 2).trans (by norm_num [tripleDim,h₃])
  constructor
  · intro x
    rw [inter_assoc, disjoint_iff_inter_eq_empty.mp hd.symm,inter_empty,card_empty]
    simp [tripleDim,h₃]
  have hl := Nat.pow_le_pow_left (erase_fixed hd h) 2
  simpa [tripleDim,h₃] using hl.trans (by simpa using square_le_pow h₃ :
      (B.card.choose 1)^2 ≤ 2^B.card)

theorem Reversible.rainbow (h : Reversible A) (hs : Partition S)
    (hc : ∀ B ∈ S, ∀ x, (A x ∩ B).card = 1) :
    Fintype.card V ^ 2 ≤ 2^(Fintype.card I) := by
  have hu := fun B hB => singleton_capacity (hc B hB) (triple_or_fixed hs hB)
  have hp : (∏ B ∈ S, (restriction (codes A (triples S)) B).card ^ 2) ≤
      ∏ B ∈ S, 2^(B.card + tripleDim B) :=
    prod_le_prod fun B hB => (hu B hB).2
  simpa using h.capacity (triples S) hs tripleDim (fun B hB => (hu B hB).1)
    (a := 1) (b := 1) (by simpa using hp)

end RankCompetition.NR01.Transfer
