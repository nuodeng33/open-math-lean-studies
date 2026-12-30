import KSFullTransform
import Mathlib.LinearAlgebra.Matrix.Trace

namespace KSFull
open NineTable
open scoped Matrix

abbrev Axis := Fin 9
abbrev Mat := Matrix C C ℤ

def eps : Axis → ℤ := Fin.cons 1 metric
def pcol : Axis → Signed := Fin.cons complexUnit
  (fun i => applyAfter (gamma i) complexUnit)
def signedMat (s : Signed) : Mat := Matrix.of (mat s)
def P (i : Axis) : Mat := signedMat (pcol i)
def chi : Mat := signedMat chiS
def dual : Mat := -chi
def E (i : Axis) : Mat := P i * dual

theorem signedComp (g h : Signed) :
    signedMat g * signedMat h = signedMat (applyAfter g h) := by
  ext x y
  simp [Matrix.mul_apply,signedMat,mat,applyAfter,mul_ite,ite_mul]
  rfl

theorem signedDiag (d : ℤ) : signedMat (diag d) = d • (1 : Mat) := by
  ext i j
  simp [signedMat,diag,mat,Matrix.one_apply,mul_ite]
  rfl

theorem epsSq (i : Axis) : eps i * eps i = 1 := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4200000
set_option maxRecDepth 4000

theorem skewP (i : Axis) : (P i)ᵀ = -P i := by
  have h : ∀ i, full (fun x y => mat (pcol i) y x) (fun x y => -mat (pcol i) x y) = true := by
    intro j
    fin_cases j <;> decide +kernel
  ext x y
  exact fullEq (h i) x y

theorem skewChi : chiᵀ = -chi := by
  have h : full (fun x y => mat chiS y x) (fun x y => -mat chiS x y) = true :=
    by decide +kernel
  ext x y
  exact fullEq h x y

theorem squareChi : chi * chi = -1 := by
  rw [chi,signedComp]
  have h : ∀ x, applyAfter chiS chiS x = diag (-1) x := by decide +kernel
  rw [funext h,signedDiag]
  simp

theorem mulDual : chi * dual = 1 := by simp [dual,squareChi]
theorem dualMul : dual * chi = 1 := by simp [dual,squareChi]

def ecol (i : Axis) := applyAfter (pcol i) chiS

theorem eColumn (i : Axis) : E i = -signedMat (ecol i) := by
  simp only [E,P,dual,chi,mul_neg,signedComp,ecol]

theorem eSquare (i : Axis) : E i * E i = eps i • (1 : Mat) := by
  have h : ∀ j x, applyAfter (ecol j) (ecol j) x = diag (eps j) x := by decide +kernel
  rw [eColumn,neg_mul_neg,signedComp,funext (h i),signedDiag]

theorem eAnti (i j : Axis) (h : i ≠ j) : E i * E j = -(E j * E i) := by
  have col : ∀ k l x, k ≠ l →
      (applyAfter (ecol k) (ecol l) x).1 = (applyAfter (ecol l) (ecol k) x).1 ∧
      (applyAfter (ecol k) (ecol l) x).2 = -(applyAfter (ecol l) (ecol k) x).2 := by
    intro k
    fin_cases k <;> decide +kernel
  rw [eColumn,eColumn,neg_mul_neg,neg_mul_neg,signedComp,signedComp]
  ext x y
  simp only [signedMat,mat,Matrix.of_apply,Matrix.neg_apply,(col i j y h).1,(col i j y h).2]
  split <;> simp

theorem eTrace (i j : Axis) :
    (E i * E j).trace = if i = j then eps i * 32 else 0 := by
  by_cases h : i = j
  · subst j
    rw [eSquare,Matrix.trace_smul]
    simp [C]
  · rw [ite_eq_right h]
    have h1 := Matrix.trace_mul_comm (E i) (E j)
    have h2 := congrArg Matrix.trace (eAnti i j h)
    rw [Matrix.trace_neg] at h2
    omega

theorem axesOmega (a b c d : C) :
  lift4 omega a b c d =
    ∑ i : Axis, eps i * square (P i) a b c d := by
  rw [Fin.sum_univ_succ,sumOmega]
  simp only [P,pcol,eps,Fin.cons_zero,Fin.cons_succ,legEq,headEq,one_mul]
  rfl

end KSFull
