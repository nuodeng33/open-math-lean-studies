module

public import Packing.Law

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

namespace Scale

def start (m h : ℕ) := m-2*first m h
def cut (m h : ℕ) := m-first m h

structure Efficient (m r h t : ℕ) : Prop where
  param : 12 ≤ h
  cycle : 0 < t
  large : 2*steps h t ≤ m
  cap : m ≤ 2^steps h t
  credit : ((totalCost m:ℝ)-r+m)*h*steps h t + 10*(m:ℝ)^2 ≤ h*(m:ℝ)^2

variable {m n r h t : ℕ}

lemma cost_mono (hn : n ≤ m) : totalCost n ≤ totalCost m := by
  have := Nat.pow_le_pow_left hn 2
  unfold totalCost
  omega

namespace Efficient

variable (e : Efficient m r h t)
include e

lemma ph : 0 < h := by have := e.param;omega
lemma positive : 0 < steps h t := steps_pos e.ph e.cycle
lemma many : 16*h ≤ steps h t :=
  le_trans (show 16*h ≤ rate h by unfold rate; have := e.ph; nlinarith)
    (Nat.le_mul_of_pos_right _ e.cycle)

lemma total : 2*h < m := by have := e.ph;have := e.many;have := e.large;omega
lemma first_pos : 0 < first m h := Nat.div_pos (by have := e.total;omega) e.ph
lemma first_le : 12*first m h ≤ m :=
  (Nat.mul_le_mul_right _ e.param).trans (Nat.mul_div_le m h)

lemma enough : first m h + 2 ≤ start m h := by
  have := e.first_pos
  have := e.first_le
  unfold start
  omega

lemma before : start m h + first m h = cut m h := by
  have := e.first_le
  unfold start cut
  omega

lemma fee (hr : r ≤ totalCost m) :
    (totalCost m-r+ m)*steps h t ≤ m^2 := by
  have pos : 0 < (h:ℝ) := by exact_mod_cast e.ph
  have le : ((totalCost m:ℝ)-r+m)*steps h t ≤ (m:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [e.credit,sq_nonneg (m:ℝ)]
  rw [←Nat.cast_sub hr] at le
  exact_mod_cast le

lemma effective (hn : n ≤ m) (hr : r ≤ totalCost n) :
    2*(m-n) ≤ first m h := by
  have cap := hr.trans (cost_mono hn)
  have cost := e.fee cap
  have gap : (m-n)*m ≤ totalCost m-r+m := by
    rw [Nat.sub_mul]
    unfold totalCost at *
    have prod := Nat.mul_le_mul_left n hn
    have le : r ≤ m^2+4*m+1 := cap
    rw [sq] at le
    rw [sq] at hr ⊢
    omega
  have le : (m-n)*steps h t ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m by have := e.total;omega)
    rw [Nat.mul_right_comm]
    exact (Nat.mul_le_mul_right _ gap).trans (by simpa [sq] using cost)
  apply (Nat.le_div_iff_mul_le e.ph).mpr
  rw [Nat.mul_right_comm,Nat.mul_comm _ (m-n)]
  exact (Nat.mul_le_mul_left _ (show 2*h ≤ steps h t by have := e.many;omega)).trans le

end Efficient
end Scale

end
end MultiplicationBudget.Packing
