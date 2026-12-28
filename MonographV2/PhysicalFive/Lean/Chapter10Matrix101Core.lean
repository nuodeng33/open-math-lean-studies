import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-! Elementary row addition and triangular factorization in characteristic 101. -/
namespace MF25.Tables101
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

abbrev K := ZMod 101
instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩
abbrev Mat (n m : ℕ) := Matrix (Fin n) (Fin m) K

def digit (w i : ℕ) : K := ((w >>> (7*i)) % 128 : ℕ)

def rows {n m : ℕ} (a : List ℕ) : Mat n m :=
  fun i j => digit (a.getD i.val 0) j.val

def cols {n m : ℕ} (a : List ℕ) : Mat n m :=
  fun i j => digit (a.getD j.val 0) i.val

def low {n : ℕ} (a : List ℕ) : Mat n n :=
  fun i j => if i < j then 0 else if i = j then 1 else digit (a.getD i.val 0) j.val

def high {n : ℕ} (a : List ℕ) : Mat n n :=
  fun i j => if j < i then 0 else digit (a.getD j.val 0) i.val

variable {n m : ℕ}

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

theorem low_det (a : List ℕ) : (low (n:=n) a).det = 1 := by
  have ht : (low (n:=n) a).IsLowerTriangular := by
    intro i j h
    change i < j at h
    simp [low,h]
  rw [det_of_isLowerTriangular _ ht]
  simp [low]

theorem det_value (a : Mat n n) (r : Fin n → Fin n) (l u : List ℕ) (d : K)
    (split : low l * high u = tune r a)
    (diag : (∏ i : Fin n, digit (u.getD i.val 0) i.val) = d) : a.det = d := by
  have ht : (high (n:=n) u).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [high,h]
  have eq := congrArg Matrix.det split
  rw [← t_mul, det_mul, det_mul, low_det, t_det, one_mul, one_mul,
    det_of_isUpperTriangular ht] at eq
  simpa only [high,lt_self_iff_false,ite_false,diag] using eq.symm

def basis (c : Fin m → Fin n) : Mat n m :=
  fun i j => if c j = i then 1 else 0

theorem solution (a : Mat n n) (x : Mat n m) (c : Fin m → Fin n)
    (unit : a.det ≠ 0) (ok : a*x = basis c) :
    ∀ i j, x i j = a⁻¹ i (c j) := by
  have h : a⁻¹ * basis c = x := by
    rw [← ok,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr unit),
      Matrix.one_mul]
  intro i j
  rw [← h]
  simp [Matrix.mul_apply,basis]

def short : Fin 4 → Fin 9 := ![0,1,2,3]
def long : Fin 5 → Fin 39 := ![0,3,7,11,15]

#print axioms det_value
#print axioms solution
end MF25.Tables101
