module

public import RankCompetition.NR01.TransferRuns

/-! Both words start and end at the same positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Runs

variable {V α β : Type*} [LinearOrder V] [DecidableEq α] [DecidableEq β]
  {W : Finset V} {f : V → α} {g : V → β}

theorem bound_nonempty (hw : W.Nonempty) (hf : Nonalternating W f) (hg : Nonalternating W g)
    (hi : ∀ x ∈ W, ∀ y ∈ W, f x = f y → g x = g y → x = y) :
    W.card + 2 ≤ 2 * (W.image f).card + 2 * (W.image g).card := by
  let A := starts W f ∪ starts W g
  let B := ends W f ∪ ends W g
  let D := W \ A
  have he (y : D) : ∃ x : B, Following W x.val y.val := by
    obtain ⟨hy,hny⟩ := mem_sdiff.mp y.property
    have h₁ : y.val ∉ starts W f := fun h => hny (mem_union_left _ h)
    have h₂ : y.val ∉ starts W g := fun h => hny (mem_union_right _ h)
    obtain ⟨x,hx⟩ := previous hy h₁
    have hb : x ∈ B := by
      by_cases h : f x = f y.val
      · exact mem_union_right _ (hg.step hx
          (fun hh => hx.2.2.1.ne (hi x hx.1 y.val hy h hh)) h₂)
      exact mem_union_left _ (hf.step hx h h₁)
    exact ⟨⟨x,hb⟩,hx⟩
  choose p hp using he
  have hinj : Function.Injective p := by
    intro x y h
    have h₁ := hp x
    have h₂ := hp y
    rw [h] at h₁
    exact Subtype.ext (le_antisymm (h₁.2.2.2 _ h₂.2.1 h₂.2.2.1) (h₂.2.2.2 _ h₁.2.1 h₁.2.2.1))
  have hc : D.card ≤ B.card := by simpa using Fintype.card_le_of_injective p hinj
  have hA : A.card+1 ≤ (W.image f).card + (W.image g).card := by
    obtain ⟨i,hi,hm⟩ := W.exists_min_image id hw
    have hl (j) (hj : j ∈ W) (h : j < i) : False := h.not_ge (hm j hj)
    have hp : 0 < (starts W f ∩ starts W g).card := card_pos.mpr ⟨i,
      mem_inter.mpr ⟨mem_filter.mpr ⟨hi,fun j hj h => (hl j hj h).elim⟩,
        mem_filter.mpr ⟨hi,fun j hj h => (hl j hj h).elim⟩⟩⟩
    exact (Nat.add_le_add (le_refl A.card) hp).trans
      ((card_union_add_card_inter _ _).le.trans (Nat.add_le_add (start_bound _ _) (start_bound _ _)))
  have hB : B.card+1 ≤ (W.image f).card + (W.image g).card := by
    obtain ⟨i,hi,hm⟩ := W.exists_max_image id hw
    have hl (j) (hj : j ∈ W) (h : i < j) : False := h.not_ge (hm j hj)
    have hp : 0 < (ends W f ∩ ends W g).card := card_pos.mpr ⟨i,
      mem_inter.mpr ⟨mem_filter.mpr ⟨hi,fun j hj h => (hl j hj h).elim⟩,
        mem_filter.mpr ⟨hi,fun j hj h => (hl j hj h).elim⟩⟩⟩
    exact (Nat.add_le_add (le_refl B.card) hp).trans
      ((card_union_add_card_inter _ _).le.trans (Nat.add_le_add (end_bound _ _) (end_bound _ _)))
  have hu : A ⊆ W := union_subset (filter_subset _ _) (filter_subset _ _)
  have hh : D.card + A.card = W.card := card_sdiff_add_card_eq_card hu
  omega

end RankCompetition.NR01.Transfer.Runs
