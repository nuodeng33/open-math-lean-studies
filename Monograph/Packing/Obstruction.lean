module

public import Packing.Matching

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open Specialization

variable {A D B : Finset ℕ} {k l r c h M e u : ℕ}

lemma drop (h : Multiplicity A M) (size : A.card ≤ B.card) :
    A.card^2 ≤ (sums A B).card*(1+M) := by
  by_cases empty : B.card=0
  · rw [show A.card=0 by omega];simp
  have pos : 0 < B.card := Nat.pos_of_ne_zero empty
  have small : B.card*A.card + (B.card^2-B.card)*M ≤ (1+M)*B.card^2 := by
    rw [add_mul,one_mul,mul_comm M (B.card^2)]
    apply Nat.add_le_add
    · rw [sq]; exact Nat.mul_le_mul_left _ size
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos 2)
  rw [mul_assoc (sums A B).card]
  exact (lower h B).trans (Nat.mul_le_mul_left _ small)

lemma Repeated.mono (h' : Repeated A h) (le : A ⊆ B) : Repeated B h := by
  obtain ⟨f,inj,mem,eq⟩ := h'
  exact ⟨f,inj,fun i => le (mem i),eq⟩

/-- An arbitrary high terminal sample, compared with every possible
multiplier set of the cut. The right hand side uses only the unused fee. -/
theorem packed (constraint : Constraint D k l r c) (sub : A ⊆ D)
    (high : ∀ a ∈ A, r < a) (clean : ¬Repeated A h) (sz : u ≤ A.card)
    (reserve : (k+2)*u+e ≤ (k+2)*(2*l+1)) (cost : totalCost (k+l) ≤ r+c+e) :
    u^2 ≤ e*(1+3*h) := by
  obtain ⟨S,inc,count⟩ := Finset.exists_subset_card_eq sz
  obtain ⟨B,size,overhead⟩ := constraint.high (inc.trans sub) (fun _ hit => high _ (inc hit))
  have enough : S.card ≤ B.card := by
    rw [count]
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k+2)
    omega
  have small := drop (controlled (fun rep => clean (rep.mono inc))) enough
  rw [count] at small
  exact small.trans (Nat.mul_le_mul_right _ (by omega))

theorem forced_repetition (constraint : Constraint D k l r c) (sub : A ⊆ D)
    (high : ∀ a ∈ A, r < a) (sz : u ≤ A.card)
    (reserve : (k+2)*u+e ≤ (k+2)*(2*l+1)) (cost : totalCost (k+l) ≤ r+c+e)
    (large : e*(1+3*h) < u^2) : Repeated A h :=
  by_contra fun no => large.not_ge (packed constraint sub high no sz reserve cost)

end
end MultiplicationBudget.Packing
