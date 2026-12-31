import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

noncomputable section

namespace QuaternionReturn

open Complex

abbrev Plane := Matrix (Fin 2) (Fin 2) ℂ

def A : Plane := !![I, 0; 0, -I]

def B : Plane := !![0, 1; -1, 0]

def C : Plane := (-1/2 : ℂ) • ((1-A)*(1+B))

theorem A_sq : A*A = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]

theorem B_sq : B*B = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]

theorem anti : A*B = -(B*A) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]

theorem residual : (1+A)*C = -(1+B) := by
  unfold C
  rw [mul_smul_comm, ← mul_assoc, add_mul, one_mul, mul_sub, mul_one, A_sq]
  simp only [sub_neg_eq_add]
  rw [← add_assoc, sub_add_cancel, add_mul, one_mul]
  module

theorem C_add : C + B*C = A-B := by
  have h : B*A = -(A*B) := by rw [anti,neg_neg]
  unfold C
  rw [mul_smul_comm, ← mul_assoc B, mul_sub, mul_one, h, sub_neg_eq_add,
    sub_mul, one_mul, add_mul, mul_add, mul_one, mul_add, mul_one, B_sq,
    mul_add, mul_one, mul_assoc A, B_sq, mul_neg, mul_one]
  module

theorem C_sub : C - B*C = A*B-1 := by
  have h : B*A = -(A*B) := by rw [anti,neg_neg]
  unfold C
  rw [mul_smul_comm, ← mul_assoc B, mul_sub, mul_one, h, sub_neg_eq_add,
    sub_mul, one_mul, add_mul, mul_add, mul_one, mul_add, mul_one, B_sq,
    mul_add, mul_one, mul_assoc A, B_sq, mul_neg, mul_one]
  module

theorem decomp (Z : Plane) : ∃ u v w x : ℂ,
    Z = u • (1 : Plane) + v • A + w • B + x • (A*B) := by
  refine ⟨(Z 0 0 + Z 1 1) / 2, I * ((Z 1 1 - Z 0 0) / 2),
          (Z 0 1 - Z 1 0) / 2, -I * ((Z 0 1 + Z 1 0) / 2), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A,B] <;>
    ring_nf <;> simp [I_sq] <;> ring

def rotation (R : Plane) (back : Bool) : Plane := if back then -R else R

def localTerm (R P : Plane) (back : Bool) : Plane := if back then R*P else P

def sumSheet (R P : Plane) (back : Bool) : Plane :=
  (1 + rotation R back) * localTerm R P back

def diffSheet (R P : Plane) (back : Bool) : Plane :=
  (rotation R back - 1) * localTerm R P back

theorem sheets (R P : Plane) (h : R*R = -1) (back : Bool) :
    sumSheet R P back = P + R*P ∧
    diffSheet R P back = (if back then P - R*P else R*P - P) := by
  cases back <;> simp [sumSheet, diffSheet, rotation, localTerm, add_mul,
    sub_mul, ← mul_assoc, h, add_comm]

end QuaternionReturn
