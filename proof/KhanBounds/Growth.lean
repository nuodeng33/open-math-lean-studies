module

public import KhanBounds.Necessary

@[expose] public section
namespace MultiplicationBudget.KhanBounds
open Polynomial BudgetAsymptotics.Circuit ReverseBounds
noncomputable section

/-- Twice the growth threshold of KHAN-SIEVE §2, including odd levels. -/
def threshold : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | k+2 => 2*threshold k

lemma next_threshold (k : ℕ) : 4 * threshold k ≤ 3 * threshold (k+1) ∧
    2 * threshold (k+1) ≤ 3 * threshold k := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih _ =>
    rw [threshold,show k+2+1=k+1+2 by omega,threshold]
    omega

lemma threshold_mono : Monotone threshold := by
  apply monotone_nat_of_le_succ
  intro k
  have := next_threshold k
  omega

variable {D : Finset ℕ} {a b z x y n e r : ℕ}

structure Crown (D : Finset ℕ) (r x y : ℕ) : Prop where
  top : x ∈ D
  next : y ∈ D
  strict : y < x
  twice : x ≤ 2*y
  small : x ≤ r
  max : ∀ j ∈ D, j ≤ r → j ≤ x
  high : rank D r = 0 ∨ r < 2*x

def potential (D : Finset ℕ) (r n e x : ℕ) : Prop :=
  ∀ k, k+e+2*rank D r ≤ 2*n+2 → threshold k ≤ 2*x

def Good (D : Finset ℕ) (r n e : ℕ) : Prop :=
  ∃ x y, Crown D r x y ∧ potential D r n e x

lemma Crown.advance (h : Crown D r x y) (ok : Choice D a b z) :
    ∃ X Y, Crown (insert z D) r X Y ∧ x ≤ X ∧ (z ≤ r → z ≤ X) := by
  rcases le_or_gt z r with low|large
  · have le : z ≤ 2*x := by
      rcases h.high with hz|big
      · have ha := h.max a ok.left (rank_zero hz ok.left)
        have := ok.ord
        have := ok.le
        omega
      omega
    have high : rank (insert z D) r = 0 ∨ r < 2*x := by
      rw [rank_insert ok.fresh,ite_eq_right low.not_gt,Nat.add_zero]
      exact h.high
    rcases le_or_gt z x with small|lt
    · refine ⟨x,y,⟨Finset.mem_insert_of_mem h.top,Finset.mem_insert_of_mem h.next,
        h.strict,h.twice,h.small,?_,high⟩,le_rfl,fun _ => small⟩
      intro j hj hl
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact small
      exact h.max _ mem hl
    refine ⟨z,x,⟨Finset.mem_insert_self ..,Finset.mem_insert_of_mem h.top,lt,le,low,
      ?_,by omega⟩,lt.le,fun _ => le_rfl⟩
    intro j hj hl
    rcases Finset.mem_insert.mp hj with rfl|mem
    · exact le_rfl
    exact (h.max _ mem hl).trans lt.le
  have ha : r < 2*x := by
    rcases h.high with hz|big
    · have hm := h.max a ok.left (rank_zero hz ok.left)
      have := ok.ord
      have := ok.le
      omega
    exact big
  refine ⟨x,y,⟨Finset.mem_insert_of_mem h.top,Finset.mem_insert_of_mem h.next,
    h.strict,h.twice,h.small,?_,Or.inr ha⟩,le_rfl,by omega⟩
  intro j hj hl
  exact h.max j ((Finset.mem_insert.mp hj).resolve_left (by omega)) hl

end
end MultiplicationBudget.KhanBounds
