module

public import Variations.Growth

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

variable {A B C D : Finset ℕ} {k l m n : ℕ}

structure Split (A B C : Finset ℕ) (k : ℕ) : Prop where
  left : B ⊆ A
  right : C ⊆ A
  disjoint : Disjoint B C
  size : B.card = k
  rest : C.card+k = A.card

def Before (B C : Finset ℕ) := ∀ i ∈ B, ∀ j ∈ C, i < j

lemma Before.mono (h : Before A B) (h₁ : C ⊆ A) (h₂ : D ⊆ B) : Before C D :=
  fun i hi j hj => h i (h₁ hi) j (h₂ hj)

lemma Before.across (h : Before A B) (h' : Before B C) (ne : B.Nonempty) : Before A C := by
  obtain ⟨j,hj⟩ := ne
  exact fun i hi k hk => (h _ hi _ hj).trans (h' _ hj _ hk)

lemma choose_small (f : ℕ → ℕ) (enough : k ≤ A.card) :
    ∃ B C, Split A B C k ∧ ∀ i ∈ B, ∀ j ∈ C, f i ≤ f j := by
  induction k generalizing A with
  | zero => exact ⟨∅,A,⟨Finset.empty_subset _,le_rfl,disjoint_bot_left,rfl,by simp⟩,by simp⟩
  | succ k ih =>
    obtain ⟨i,hi,small⟩ := Finset.exists_min_image A f (Finset.card_pos.mp (by omega))
    have card := Finset.card_erase_of_mem hi
    obtain ⟨B,C,h,ordered⟩ := ih (A := A.erase i) (by omega)
    have sub : B ⊆ A := h.left.trans (Finset.erase_subset ..)
    have sub' : C ⊆ A := h.right.trans (Finset.erase_subset ..)
    have fresh : i ∉ B := fun hit => Finset.notMem_erase _ _ (h.left hit)
    refine ⟨insert i B,C,⟨Finset.insert_subset hi sub,sub',?_,?_,?_⟩,?_⟩
    · apply Finset.disjoint_left.mpr
      intro j hj hc
      rcases Finset.mem_insert.mp hj with rfl|hb
      · exact Finset.notMem_erase _ _ (h.right hc)
      exact Finset.disjoint_left.mp h.disjoint hb hc
    · rw [Finset.card_insert_of_notMem fresh,h.size]
    · have := h.rest
      omega
    intro j hj u hu
    rcases Finset.mem_insert.mp hj with rfl|hb
    · exact small _ (sub' hu)
    exact ordered _ hb _ hu

theorem take_block (enough : k ≤ A.card) : ∃ B C, Split A B C k ∧ Before B C := by
  obtain ⟨B,C,h,ordered⟩ := choose_small id enough
  refine ⟨B,C,h,?_⟩
  intro i hi j hj
  exact lt_of_le_of_ne (ordered _ hi _ hj)
    (fun e => Finset.disjoint_left.mp h.disjoint hi (e ▸ hj))

end
end MultiplicationBudget.Variations
