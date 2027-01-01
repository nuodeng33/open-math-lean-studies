import ObPattern
import Mathlib.Data.Fintype.Pi

namespace FullRows
open Finset
abbrev Bit (k : ℕ) := Fin k → Bool
def off (k : ℕ) : Bit k := fun _ => false
abbrev Mark (k : ℕ) := {x : Bit k // x ≠ off k}
variable {k : ℕ}

def letter (a b : Bool) : ℤ := if a && b then -1 else 1
def sign (x y : Bit k) : ℤ := ∏ i, letter (x i) (y i)

def toggle (i : Fin k) (x : Bit k) : Bit k :=
  fun j => if j=i then !(x j) else x j

theorem toggle_inv (i : Fin k) : Function.Involutive (toggle i) := by
  intro x
  funext j
  by_cases e : j=i <;> simp [toggle,e]

theorem product_sign (x y z : Bit k) (i : Fin k) (h : y i ≠ z i) :
    sign (toggle i x) y * sign (toggle i x) z = -(sign x y * sign x z) := by
  simp only [sign,← prod_mul_distrib]
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), ← neg_mul]
  congr 1
  · simp only [toggle]
    revert h
    cases x i <;> cases y i <;> cases z i <;> decide
  · refine prod_congr rfl (fun j hj => ?_)
    simp [toggle,(mem_erase.mp hj).1]

theorem zero_inner {y z : Bit k} (h : y≠z) : ∑ x, sign x y * sign x z = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ z i := by
    by_contra hh
    push Not at hh
    exact h (funext hh)
  let e : Bit k ≃ Bit k := ⟨toggle i,toggle i,toggle_inv i,toggle_inv i⟩
  have l := e.sum_comp (fun x => sign x y * sign x z)
  change ∑ x, sign (toggle i x) y * sign (toggle i x) z = _ at l
  simp only [fun x => product_sign x y z i hi, sum_neg_distrib] at l
  omega

theorem unit_sign (x y : Bit k) : sign x y * sign x y = 1 := by
  rw [sign,← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  cases x i <;> cases y i <;> decide

theorem zero_sign (y : Mark k) : ∑ x, sign x y.val = 0 := by
  have l := zero_inner y.property
  simpa [sign,letter,off] using l

theorem num_marks (k : ℕ) : Fintype.card (Mark k) = 2^k - 1 := by
  rw [Fintype.card_subtype_compl (fun x => x=off k)]
  simp [Bit]

end FullRows
