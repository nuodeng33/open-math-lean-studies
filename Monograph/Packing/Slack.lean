module

public import Packing.PowerLaw

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

namespace Scale

def allowance (m h t : ℕ) := 16*h*size m h t

variable {m h t r : ℕ}

namespace Efficient

variable (e : Efficient m r h t)
include e

lemma fee_square (le : r ≤ totalCost m) : 4*(totalCost m-r) ≤ first m h ^ 2 := by
  have positive := e.positive
  have big := e.total
  have f : m ≤ 2*h*first m h := multiplicity h big.le e.ph
  have rate' : 16*h^2 ≤ steps h t := Nat.le_mul_of_pos_right _ e.cycle
  have paid := e.fee le
  have ge : (totalCost m-r)*(16*h^2) ≤ (2*h*first m h)^2 :=
    (Nat.mul_le_mul (Nat.le_add_right _ m) rate').trans (paid.trans (Nat.pow_le_pow_left f 2))
  have ph := e.ph
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*h^2 by positivity)
  linarith only [ge]

lemma fee_linear (le : r ≤ totalCost m) :
    4*(totalCost m-r) ≤ first m h * allowance m h t := by
  have positive := e.positive
  have f : m ≤ 2*h*first m h := multiplicity h e.total.le e.ph
  have s : m ≤ 2*steps h t*size m h t := multiplicity _ e.large positive
  have high : m^2 ≤ 2*h*first m h*(2*steps h t*size m h t) := by
    rw [sq]
    exact Nat.mul_le_mul f s
  have bound := (e.fee le).trans high
  apply Nat.le_of_mul_le_mul_right _ positive
  unfold allowance
  linarith only [bound,show 0 ≤ m*steps h t from Nat.zero_le _]

lemma slot_pos : 0 < allowance m h t := by
  have p : 0 < size m h t := Nat.div_pos (by have := e.large;omega) e.positive
  have := e.ph
  unfold allowance
  positivity

lemma reserve {n u : ℕ} (le : r ≤ totalCost m) (later : 2*(m-n) ≤ first m h)
    (low : 2*u ≤ first m h) :
    (cut m h+2)*u+(totalCost m-r) ≤ (cut m h+2)*(2*(n-cut m h)+1) := by
  have hi := e.first_le
  have h₁ : first m h ≤ cut m h+2 := by unfold cut;omega
  have h₂ : first m h ≤ 2*((2*(n-cut m h)+1)-u) := by unfold cut;omega
  have h₃ := Nat.mul_le_mul h₁ h₂
  have h₄ := e.fee_square le
  have h₅ : u ≤ 2*(n-cut m h)+1 := by omega
  have := Nat.mul_le_mul_left (cut m h+2) h₅
  rw [←mul_assoc,Nat.mul_comm _ 2,mul_assoc,Nat.mul_sub] at h₃
  rw [sq] at h₄
  omega

end Efficient
end Scale

end
end MultiplicationBudget.Packing
