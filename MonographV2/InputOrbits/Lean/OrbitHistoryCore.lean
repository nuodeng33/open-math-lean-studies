import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases

/-! Exact determinant certificates using row additions and triangular integer multipliers. -/
namespace MF25.FullOrbit.History
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

abbrev Mat (n m : ℕ) := Matrix (Fin n) (Fin m) ℤ

/-- A word stores biased signed integers, with the low field first. -/
structure Packed where
  width : ℕ
  words : List ℕ

def atDigit (p : Packed) (i j : ℕ) : ℤ :=
  ((((p.words.getD i 0) >>> (p.width*j)) % 2^p.width : ℕ) : ℤ) -
    ((2:ℤ)^(p.width-1))

def columns {n : ℕ} (p : Packed) : Mat n n := fun i j => atDigit p j.val i.val
def lower {n : ℕ} (p : Packed) : Mat n n :=
  fun i j => if i < j then 0 else atDigit p i.val j.val
def upper {n : ℕ} (p : Packed) : Mat n n :=
  fun i j => if j < i then 0 else atDigit p i.val j.val

variable {n : ℕ}

def T (r : Fin n → Fin n) : Mat n n :=
  fun i j => (if i = j then 1 else 0) + (if i < r i then if r i = j then 1 else 0 else 0)

def tune (r : Fin n → Fin n) (a : Mat n n) : Mat n n :=
  fun i j => a i j + if i < r i then a (r i) j else 0

theorem t_mul (r : Fin n → Fin n) (a : Mat n n) : T r * a = tune r a := by
  ext i j
  by_cases h : i < r i <;> simp [Matrix.mul_apply, T, tune, h, add_mul, Finset.sum_add_distrib]

theorem t_det (r : Fin n → Fin n) : (T r).det = 1 := by
  have ut : (T r).IsUpperTriangular := by
    intro i j h
    change j < i at h
    by_cases l : i < r i
    · simp [T,h.ne',l,(h.trans l).ne']
    · simp [T,h.ne',l]
  have diag (i : Fin n) : T r i i = 1 := by
    by_cases h : i < r i
    · simp [T,h,h.ne']
    · simp [T,h]
  rw [det_of_isUpperTriangular ut]
  simp [diag]


def diagonal (n : ℕ) (p : Packed) := ∏ i : Fin n, atDigit p i.val i.val

theorem determinant_of_rows (a : Mat n n) (r : Fin n → Fin n) (L U : Packed) (d : ℤ)
    (elim : lower L * tune r a = upper U) (nz : diagonal n L ≠ 0)
    (product : diagonal n U = diagonal n L * d) : a.det = d := by
  have hl : (lower (n:=n) L).IsLowerTriangular := by
    intro i j h
    change i < j at h
    simp [lower,h]
  have hu : (upper (n:=n) U).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [upper,h]
  have ht := congrArg Matrix.det elim
  rw [← t_mul,det_mul,det_mul,t_det,one_mul,det_of_isLowerTriangular _ hl,
    det_of_isUpperTriangular hu] at ht
  have eq : diagonal n L * a.det = diagonal n U := by
    simpa only [diagonal,lower,upper,lt_self_iff_false,ite_false] using ht
  exact mul_left_cancel₀ nz (eq.trans product)

#print axioms determinant_of_rows
end MF25.FullOrbit.History
