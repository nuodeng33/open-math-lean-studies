module

public import Variations.Collect

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule

variable {K : Type} [Field K] {A B : Finset ℕ} {x : ℕ → K[X]} {S T : Space K}

/-- Select nonpivot positions greedily, in chronological order. Every
unselected vector is already in the span of S and earlier nonpivots. -/
structure Echelon (S : Space K) (x : ℕ → K[X]) (A B : Finset ℕ) : Prop where
  sub : B ⊆ A
  equal : S ⊔ collect x B = S ⊔ collect x A
  count : finrank K S+B.card = finrank K ↥(S ⊔ collect x A)
  earlier : ∀ i ∈ A, i ∉ B → x i ∈ S ⊔ collect x (prior B i)

theorem echelon (S : Space K) (x : ℕ → K[X]) (A : Finset ℕ) (hs : FiniteDimensional K S) :
    ∃ B, Echelon S x A B := by
  induction A using Finset.induction_on_max with
  | empty => exact ⟨∅,le_rfl,rfl,by rw [collect_empty,sup_bot_eq,Finset.card_empty,Nat.add_zero],by simp⟩
  | @insert i A later ih =>
    obtain ⟨B,h⟩ := ih
    have update : S ⊔ collect x (insert i A) = (S ⊔ collect x A) ⊔ span K {x i} := by
      rw [collect_insert,←sup_assoc]
    by_cases hit : x i ∈ S ⊔ collect x A
    · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem ..).mpr hit)] at update
      refine ⟨B,⟨h.sub.trans (Finset.subset_insert ..),h.equal.trans update.symm,
        h.count.trans (by rw [update]),?_⟩⟩
      intro j hj hn
      rcases Finset.mem_insert.mp hj with rfl|mem
      · rw [prior_all (fun j hj => later j (h.sub hj)),h.equal]
        exact hit
      exact h.earlier _ mem hn
    have finite := (collect_bound x A).finite
    have fresh : i ∉ B := fun mem => hit (Submodule.mem_sup_right (at_mem _ (h.sub mem)))
    refine ⟨insert i B,⟨Finset.insert_subset_insert _ h.sub,?_,?_,?_⟩⟩
    · rw [update,collect_insert,←sup_assoc,h.equal]
    · rw [Finset.card_insert_of_notMem fresh,←Nat.add_assoc,h.count,update]
      exact (adjoin_rank hit).symm
    intro j hj hn
    obtain ⟨ne,notin⟩ := not_or.mp (mt Finset.mem_insert.mpr hn)
    apply (show S ⊔ collect x (prior B j) ≤ S ⊔ collect x (prior (insert i B) j) from
      sup_le_sup_left (collect_subset _ (prior_subset (Finset.subset_insert ..) j)) _)
    exact h.earlier _ ((Finset.mem_insert.mp hj).resolve_left ne) notin

end
end MultiplicationBudget.Variations
