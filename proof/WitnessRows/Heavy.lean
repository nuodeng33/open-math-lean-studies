module

public import WitnessRows.Rows
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
namespace MultiplicationBudget.WitnessRows
open Finset
noncomputable section

open scoped Pointwise
variable {A D C : Finset ℤ} {x y d : ℤ} {M R N : ℕ}

def heavy (A D : Finset ℤ) (R : ℕ) :=
  (A+D).filter fun x => R < (row A D x).card

def mass (A D C : Finset ℤ) := ∑ x ∈ C, (row A D x).card

lemma heavy_mass (A D : Finset ℤ) (R : ℕ) :
    R*(heavy A D R).card ≤ mass A D (heavy A D R) := by
  rw [mul_comm,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun _ hi => (mem_filter.mp hi).2.le

lemma intersect_sum (h : sparse A M) (D C : Finset ℤ) :
    ∑ x ∈ C, ∑ y ∈ C, (row A D x ∩ row A D y).card ≤
      mass A D C + M*C.card^2 := by
  have bound (x : ℤ) : ∑ y ∈ C, (row A D x ∩ row A D y).card ≤
      (row A D x).card + M*C.card := by
    have cmp : ∑ y ∈ C, (row A D x ∩ row A D y).card ≤
        ∑ y ∈ C, ((if x=y then (row A D x).card else 0)+M) := by
      apply sum_le_sum
      intro y _
      split
      next eq => rw [eq,inter_self];omega
      next ne => simpa using intersect h ne D
    refine cmp.trans ?_
    rw [sum_add_distrib,sum_ite_eq,sum_const,smul_eq_mul,mul_comm M]
    split <;> omega
  refine (sum_le_sum (s := C) (fun x _ => bound x)).trans_eq ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,mass]
  ring

lemma incidence (h : sparse A M) (D C : Finset ℤ) :
    mass A D C ^ 2 ≤ D.card * (mass A D C + M*C.card^2) := by
  have le := sq_sum_le_card_mul_sum_sq (s := D) (f := count A D C)
  rw [count_sum,count_sq] at le
  exact le.trans (Nat.mul_le_mul_left _ (intersect_sum h D C))

theorem heavy_le (h : sparse A M) (small : 2*D.card*M ≤ R^2) :
    mass A D (heavy A D R) ≤ 2*D.card := by
  let C := heavy A D R
  let L := mass A D C
  have le : L^2 ≤ D.card*(L+M*C.card^2) := incidence h _ _
  have cmp : 2*D.card*M*C.card^2 ≤ L^2 := calc
    _ ≤ R^2*C.card^2 := Nat.mul_le_mul_right _ small
    _ = (R*C.card)^2 := (mul_pow ..).symm
    _ ≤ _ := Nat.pow_le_pow_left (heavy_mass A D R) 2
  change L ≤ 2*D.card
  rcases Nat.eq_zero_or_pos L with zero|pos
  · omega
  exact Nat.le_of_mul_le_mul_right (by linarith only [le,cmp]) pos

lemma heavy_energy (h : sparse A M) (small : 2*D.card*M ≤ R^2) :
    ∑ x ∈ heavy A D R, (row A D x).card ^ 2 ≤ 2*D.card^2 := by
  have le := sum_le_sum (s := heavy A D R) (fun x _ =>
    Nat.mul_le_mul_right (row A D x).card (row_le A D x))
  simp only [←sq,←mul_sum] at le
  exact le.trans ((Nat.mul_le_mul_left D.card (heavy_le h small)).trans_eq (by ring))

end
end MultiplicationBudget.WitnessRows
