module

public import Specialization.Main
public import Mathlib.Combinatorics.Additive.Energy

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open Finset
open scoped Pointwise

variable {A D : Finset ℕ} {x y M : ℕ}

/-- Avoid truncated subtraction on natural numbers. -/
def pairs (A : Finset ℕ) (x y : ℕ) := (A ×ˢ A).filter fun p => p.1+x=p.2+y

lemma pair_mem {p : ℕ × ℕ} :
    p ∈ pairs A x y ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1+x=p.2+y := by
  rw [pairs,mem_filter,mem_product,and_assoc]

lemma diagonal (A : Finset ℕ) (x : ℕ) : (pairs A x x).card = A.card := by
  have eq : pairs A x x = A.diag := by ext p; simp [pair_mem,mem_diag];aesop
  rw [eq,Finset.diag_card]

def Multiplicity (A : Finset ℕ) (M : ℕ) :=
  ∀ x y : ℕ, x ≠ y → (pairs A x y).card ≤ M

lemma energy (A D : Finset ℕ) :
    addEnergy A D = ∑ p ∈ D ×ˢ D, (pairs A p.1 p.2).card := by
  simp only [addEnergy,pairs,Finset.card_filter]
  rw [Finset.sum_product,Finset.sum_comm]

lemma energy_bound (h : Multiplicity A M) (D : Finset ℕ) :
    addEnergy A D ≤ D.card*A.card + (D.card^2-D.card)*M := by
  rw [energy]
  have bound : ∑ p ∈ D ×ˢ D, (pairs A p.1 p.2).card ≤
      ∑ p ∈ D ×ˢ D, if p.1=p.2 then A.card else M := by
    apply Finset.sum_le_sum
    intro p _
    split
    · rename_i eq
      rw [eq,diagonal]
    exact h _ _ (by assumption)
  apply bound.trans
  rw [Finset.sum_product]
  have each (x : ℕ) (hx : x ∈ D) :
      (∑ y ∈ D, if x=y then A.card else M)=A.card + (D.card-1)*M := by
    rw [←Finset.add_sum_erase _ _ hx,ite_eq_left rfl]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => M) (fun y hy => ite_eq_right
      (Finset.mem_erase.mp hy).1.symm),Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem hx]
  rw [Finset.sum_congr rfl each,Finset.sum_const,smul_eq_mul,Nat.mul_add,←Nat.mul_assoc,
    Nat.mul_sub,Nat.mul_one,←sq]

theorem lower (h : Multiplicity A M) (D : Finset ℕ) :
    A.card^2*D.card^2 ≤ (sums A D).card*(D.card*A.card+(D.card^2-D.card)*M) := by
  have eq : A + D = sums A D := rfl
  rw [←eq]
  exact (le_card_add_mul_addEnergy A D).trans (Nat.mul_le_mul_left _ (energy_bound h D))

end
end MultiplicationBudget.Packing
