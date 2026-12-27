module

public import RankCompetition.NR01.TransferTenPartners
public import RankCompetition.NR01.TransferTenSelect
public import RankCompetition.NR01.TransferTenLarge

/-! At the chosen facet equality holds in both estimates. All
thirty rows of the reduced slice occur, and each noninitial
birth uses just one or two labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

variable {W : Submodule ℝ V10} {b : V10} {a : Fin 10}

namespace Deletion
variable (R : Deletion W b a)

lemma label_count (H : Input W b) (hn : 39 ≤ Fintype.card (Points W b)) :
    (lower R.below 1).card ≤ through W b 2 a := by
  rw [through_two]
  have hs : lower R.below 1 ⊆ (projectSet a (adjacent W b a)).image (fun i => {i}) := by
    intro S hS
    obtain ⟨j,rfl⟩ := card_eq_one.mp (mem_lower.mp hS).1
    obtain ⟨T,hT,hj⟩ := R.across (R.below_on hS) (R.above_on H hn j)
    obtain ⟨x,hx⟩ := mem_masks.mp ((R.rim_iff H T).mp hT)
    refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    refine adjacent_iff.mpr ⟨a.succAbove_ne j,x,?_⟩
    rw [hx]
    exact ⟨mem_insert_self _ _,mem_insert_of_mem (mem_image_of_mem _ hj)⟩
  have hsub : (projectSet a (adjacent W b a)).image a.succAbove ⊆ adjacent W b a := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  have hl := card_le_card hsub
  rw [card_image_of_injective _ Fin.succAbove_right_injective] at hl
  exact (card_le_card hs).trans (card_image_le.trans hl)

theorem sharp (H : Input W b) (ha : Chosen W b a) :
    Fintype.card (Points R.U R.c) = 30 ∧ Narrow R.below ∧
      ((Fintype.card (Points W b) = 40 ∧ R.below.card ≤ 10 ∧
        (lower R.below 1).card = 8 ∧ (fixedAt W b a).card = 10 + R.below.card) ∨
       (Fintype.card (Points W b) = 42 ∧ R.below.card ≤ 9 ∧
        (lower R.below 1).card = 9 ∧ (fixedAt W b a).card = 12 + R.below.card)) := by
  have h₀ := R.total_count H
  have h₁ := R.rim_balance
  have h₂ := R.rim_count H
  have h₃ := (R.gen.nine_count R.ray (Fintype.card_fin 9) R.dim).1
  have h₄ := R.label_count H ha.many
  have h₅ := ha.size
  have h₆ := ha.pairs
  have h₇ := (counts H.gen H.ray H.dim ha.many).2
  obtain ⟨_,h₈,h₉⟩ := R.swept.bounds (R.below_nonempty H ha.many)
  exact ⟨by omega,h₉ (by omega),by omega⟩

end Deletion

end RankCompetition.NR01.Odd.Ten.CapGeometry
