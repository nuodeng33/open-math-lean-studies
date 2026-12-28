module

public import AResultant.Weighted
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! A-QUADRIC-INFINITY §2. The two sets of weights for the Sylvester matrix. -/
@[expose] public section
namespace MultiplicationBudget.AResultant
open Polynomial Matrix
noncomputable section

variable {R : Type*} [CommRing R]

abbrev I := Fin (5 + 6)

/-- The rows, in order, are the five shifts of f and the six shifts of g. -/
def rows (f g : R[X]) : Matrix I I R := (sylvester g f 5 6)ᵀ

theorem det_rows (f g : R[X]) : (rows f g).det = resultant f g 6 5 := by
  rw [rows,det_transpose,←resultant,resultant_comm]
  norm_num

theorem rows_left (f g : R[X]) (i : Fin 5) (j : I) :
    rows f g (i.castAdd 6) j =
      if i.val ≤ j.val ∧ j.val ≤ i.val + 6 then f.coeff (j.val-i.val) else 0 := by
  simp only [rows,transpose_apply,sylvester,of_apply,Fin.addCases_left,Set.mem_Icc]

theorem rows_right (f g : R[X]) (i : Fin 6) (j : I) :
    rows f g (i.natAdd 5) j =
      if i.val ≤ j.val ∧ j.val ≤ i.val + 5 then g.coeff (j.val-i.val) else 0 := by
  simp only [rows,transpose_apply,sylvester,of_apply,Fin.addCases_right,Set.mem_Icc]

def dx : ℕ → ℕ
  | 0 => 6
  | 1 | 2 => 5
  | 3 => 4
  | 4 => 3
  | 5 => 1
  | _ => 0

def dy (i : ℕ) := dx i - 1
def dz (i : ℕ) := 4 - i
def ey (i : ℕ) := 2 - i

def rowD : I → ℕ := ![4,3,3,2,1,5,4,4,3,2,0]
def colD : I → ℕ := ![10,9,9,8,8,7,6,5,4,2,1]
def rowE : I → ℕ := ![4,5,5,5,5,2,3,4,5,5,5]
def colE : I → ℕ := ![0,1,2,3,4,5,5,5,5,5,5]

theorem sumD : ∑ j, colD j ≤ 38 + ∑ i, rowD i := by
  decide +kernel
theorem sumE : ∑ i, rowE i = 8 + ∑ j, colE j := by
  decide +kernel
theorem leftD : ∀ (i : Fin 5) (j : I), i.val ≤ j.val ∧ j.val ≤ i.val + 6 →
    dx (j.val-i.val) + rowD (i.castAdd 6) ≤ colD j := by decide +kernel
theorem rightD : ∀ (i : Fin 6) (j : I), i.val ≤ j.val ∧ j.val ≤ i.val + 5 →
    dy (j.val-i.val) + rowD (i.natAdd 5) ≤ colD j := by decide +kernel
theorem leftE : ∀ (i : Fin 5) (j : I), i.val ≤ j.val ∧ j.val ≤ i.val + 6 →
    rowE (i.castAdd 6) ≤ dz (j.val-i.val) + colE j := by decide +kernel
theorem rightE : ∀ (i : Fin 6) (j : I), i.val ≤ j.val ∧ j.val ≤ i.val + 5 →
    rowE (i.natAdd 5) ≤ ey (j.val-i.val) + colE j := by decide +kernel

end
end MultiplicationBudget.AResultant
