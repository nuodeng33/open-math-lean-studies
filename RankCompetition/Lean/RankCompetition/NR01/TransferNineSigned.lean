module

public import RankCompetition.NR01.TransferNineSignBits
public import RankCompetition.NR01.TransferNineCutBatches

/-! All cuts in the 276 tables have nonzero witnesses
on four coordinates. The first two theorems only need
the listed supports to occur on nonnegative vectors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

open RankCompetition.NR01.Gale.Flag

variable {V : Submodule ℝ E} {u b : E} {p : Equiv.Perm Label} {i : Fin 276} {A B : ℕ}

theorem signed_cuts_of_occurs (g : General V) (h : ∀ m ∈ row i, Signs.Occurs V p m)
    (hc : (A,B) ∈ cuts i.val) :
    ∃ z ∈ V, z ≠ 0 ∧ (support z).card = 4 ∧
      (∀ j, 0 < z j → A.testBit (p j).val = true) ∧
      (∀ j, z j < 0 → B.testBit (p j).val = true) := by
  rw [Signs.Batch.finish Signs.all_batches i] at hc
  exact Signs.witness g h hc

theorem signed_cuts_of_positive (g : General V)
    (h : ∀ m ∈ row i, ∃ x ∈ V, (∀ j, 0 ≤ x j) ∧ code ((support x).image p) = m)
    (hc : (A,B) ∈ cuts i.val) :
    ∃ z ∈ V, z ≠ 0 ∧ (support z).card = 4 ∧
      (∀ j, 0 < z j → A.testBit (p j).val = true) ∧
      (∀ j, z j < 0 → B.testBit (p j).val = true) := by
  refine signed_cuts_of_occurs g ?_ hc
  intro m hm
  obtain ⟨x,hx,hp,rfl⟩ := h m hm
  refine ⟨x,hx,hp,fun j => ?_⟩
  rw [test_code,mem_image,← mem_support]
  exact ⟨fun ⟨l,hl,he⟩ => p.injective he ▸ hl,fun h => ⟨_,h,rfl⟩⟩

theorem signed_cuts (g : General V) (a : Anchor V u b)
    (h : Represents (tangent V u) b p (row i)) (hc : (A,B) ∈ cuts i.val) :
    ∃ z ∈ V, z ≠ 0 ∧ (support z).card = 4 ∧
      (∀ j, 0 < z j → A.testBit (p j).val = true) ∧
      (∀ j, z j < 0 → B.testBit (p j).val = true) := by
  refine signed_cuts_of_positive g ?_ hc
  intro m hm
  obtain ⟨x,hx⟩ := (h m).mp hm
  exact ⟨x.val,((a.feasible x.val).mp x.property.1).1,x.property.1.2,hx⟩

end RankCompetition.NR01.Odd.Nine
