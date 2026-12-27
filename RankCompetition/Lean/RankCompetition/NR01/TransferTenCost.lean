module

public import RankCompetition.NR01.TransferTenBirth

/-! Track labels and four-element subsets in each prefix.
A singleton birth introduces one label. A birth of size
at least three makes the final bound strict. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

variable {A : NineSets} {X D : Finset (Fin 9)}

lemma Birth.first (h : Birth ∅ X D) : D = ∅ := by
  have hn := h.2 ∅ (empty_subset _)
  simp at hn
  exact hn

lemma Birth.started (h : Birth A X D) (ha : A.Nonempty) : 1 ≤ D.card := by
  obtain ⟨Y,hY⟩ := ha
  have hn := (h.2 ∅ (empty_subset _)).mp ⟨Y,hY,empty_subset _⟩
  exact card_pos.mpr (ne_empty_iff_nonempty.mp fun e => hn (e ▸ Subset.refl _))

lemma Birth.cost (h : Birth A X D) (hx : X.card = 5) {k : ℕ} (hk : k ≤ 5) :
    (lower (insert X A) k).card =
      (lower A k).card + (5-D.card).choose (5-k) := by
  have he : lower (insert X A) k =
      lower A k ∪ ((X.powersetCard k).filter (fun S => D ⊆ S)) := by
    ext S
    rw [mem_lower,mem_union,mem_lower,mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨hs,Y,hY,hsub⟩
      rcases mem_insert.mp hY with rfl|hY
      · by_cases hd : D ⊆ S
        · exact .inr ⟨⟨hsub,hs⟩,hd⟩
        exact .inl ⟨hs,(h.2 S hsub).mpr hd⟩
      exact .inl ⟨hs,Y,hY,hsub⟩
    rintro (⟨hs,Y,hY,hsub⟩|⟨⟨hsub,hs⟩,_⟩)
    · exact ⟨hs,Y,mem_insert_of_mem hY,hsub⟩
    exact ⟨hs,X,mem_insert_self _ _,hsub⟩
  rw [he,card_union_of_disjoint]
  · have hc := interval_card h.1 (hk.trans_eq hx.symm)
    rw [hx] at hc
    refine congrArg ((lower A k).card + ·) (Eq.trans ?_ hc)
    apply congrArg Finset.card
    ext S
    simp
  apply disjoint_left.mpr
  intro S hs ht
  obtain ⟨hS,hd⟩ := mem_filter.mp ht
  exact (h.2 _ (mem_powersetCard.mp hS).1).mp (mem_lower.mp hs).2 hd

inductive Narrow : NineSets → Prop
  | empty : Narrow ∅
  | add {A : NineSets} {X D : Finset (Fin 9)} :
      Narrow A → X.card = 5 → X ∉ A → Birth A X D → D.card ≤ 2 → Narrow (insert X A)

lemma cost_step (j : ℕ) (hj : 1 ≤ j) (hl : j ≤ 5) :
    (5-j).choose (5-1) ≤ 1 ∧ (5-j).choose (5-4) ≤ (5-j).choose (5-1) + 3 ∧
      ((5-j).choose (5-4) = (5-j).choose (5-1) + 3 → j ≤ 2) := by
  interval_cases j <;> decide

lemma Swept.bounds (h : Swept A) (ha : A.Nonempty) :
    (lower A 1).card ≤ A.card + 4 ∧
    (lower A 4).card + 3 ≤ (lower A 1).card + 3 * A.card ∧
    ((lower A 4).card + 3 = (lower A 1).card + 3 * A.card → Narrow A) := by
  induction h with
  | empty => exact False.elim (not_nonempty_empty ha)
  | @add A X D _ hx hn hb ih =>
    rw [hb.cost hx (by decide : 1 ≤ 5),hb.cost hx (by decide : 4 ≤ 5),card_insert_of_notMem hn]
    rcases A.eq_empty_or_nonempty with rfl|hA
    · rw [hb.first]
      have he (k : ℕ) : lower (∅ : NineSets) k = ∅ := by ext;simp
      rw [he,he,card_empty,card_empty]
      exact ⟨by decide,by decide,fun _ => .add .empty hx hn hb (by rw [hb.first];decide)⟩
    obtain ⟨hu,hv,hh⟩ := ih hA
    obtain ⟨hc,hq,hr⟩ := cost_step _ (hb.started hA) ((card_le_card hb.1).trans_eq hx)
    refine ⟨by omega,by omega,fun h => ?_⟩
    exact .add (hh (by omega)) hx hn hb (hr (by omega))

end RankCompetition.NR01.Odd.Ten.CapGeometry
