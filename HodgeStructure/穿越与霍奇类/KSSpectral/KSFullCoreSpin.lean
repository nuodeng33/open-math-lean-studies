import KSFullBand
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

namespace KSClifford.System
open Finset
open scoped Matrix

variable {K I N : Type*} [Field K] [Fintype N] [DecidableEq N]
variable [Fintype I] (F : System K I N)

def dot (x y : I → K) := ∑ i, F.ν i * x i * y i

def vec (x : I → K) := ∑ i, x i • F.E i

def plane (x : I → K) := F.vec x * F.χ

def rotation (x y : I → K) := F.vec x * F.vec y

def D₂ (g A : Mat K N) := g*A + A*gᵀ

theorem plane_apply (x : I → K) :
    F.plane x = ∑ i, x i • F.P i := by
  simp only [plane,vec,sum_mul,smul_mul_assoc,P]

theorem liftCompat (x : I → K) : F.vec x * F.χ = F.χ * (F.vec x)ᵀ := by
  have h := F.goodSum (fun i => x i • F.E i) univ (fun i => F.goodSmul _ (F.goodE i))
  have k : (F.vec x)ᵀ * F.dual = F.dual * F.vec x := (F.adjoint _).mp h
  calc
    _ = F.χ * (F.dual * F.vec x) * F.χ := by rw [←Matrix.mul_assoc,F.inverse,one_mul]
    _ = _ := by rw [←k,Matrix.mul_assoc,Matrix.mul_assoc,F.inverse',mul_one]

omit [Fintype I] in
theorem antiLetters [DecidableEq I] (i j : I) :
    F.E i * F.E j + F.E j * F.E i =
        if j = i then (2 * F.ν i) • (1:Mat K N) else 0 := by
  by_cases h : j = i
  · subst j
    rw [F.sq,ite_eq_left rfl,mul_smul,two_smul]
  · rw [F.anti _ _ (Ne.symm h),ite_eq_right h,neg_add_cancel]

theorem letter_anti [DecidableEq I] (i : I) (y : I → K) :
    F.E i * F.vec y + F.vec y * F.E i = (2*F.ν i*y i) • (1:Mat K N) := by
  rw [vec,mul_sum,sum_mul,←sum_add_distrib]
  simp only [mul_smul_comm,smul_mul_assoc,←smul_add,antiLetters,
     smul_ite,smul_zero,sum_ite_eq',mem_univ,ite_true,smul_smul]
  rw [mul_comm (y i)]

theorem clifford [DecidableEq I] (x y : I → K) :
    F.vec x * F.vec y + F.vec y * F.vec x = (2 * F.dot x y) • (1:Mat K N) := by
  rw [show F.vec x = ∑ i, x i • F.E i by rfl,sum_mul,mul_sum,←sum_add_distrib]
  simp only [smul_mul_assoc,mul_smul_comm,←smul_add,letter_anti,smul_smul,dot,mul_sum,sum_smul]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  ring

theorem vecSquare [CharZero K] [DecidableEq I] (x : I → K) : F.vec x * F.vec x = F.dot x x • (1:Mat K N) := by
  have h := F.clifford x x
  rw [mul_smul,←two_smul K] at h
  exact smul_right_injective _ (by norm_num : (2:K) ≠ 0) h

theorem swap [DecidableEq I] {x y : I → K} (h : F.dot x y = 0) :
    F.vec y * F.vec x = -(F.vec x * F.vec y) := by
  have a := F.clifford x y
  rw [h,mul_zero,zero_smul] at a
  exact eq_neg_of_add_eq_zero_right a

theorem complex [CharZero K] [DecidableEq I] (x y : I → K) (hx : F.dot x x = 1) (hy : F.dot y y = 1)
    (h : F.dot x y = 0) :
    F.rotation x y * F.rotation x y = -1 := by
  rw [rotation,Matrix.mul_assoc,← Matrix.mul_assoc (F.vec y),F.swap h,neg_mul,
      Matrix.mul_assoc (F.vec x),F.vecSquare y,hy,one_smul,mul_one,mul_neg,
      F.vecSquare x,hx,one_smul]

theorem dChi [DecidableEq I] {x y : I → K} (h : F.dot x y = 0) : D₂ (F.rotation x y) F.χ = 0 := by
  rw [D₂,rotation,Matrix.transpose_mul,←Matrix.mul_assoc F.χ,
      ←F.liftCompat,Matrix.mul_assoc (F.vec y),←F.liftCompat,
      ←Matrix.mul_assoc (F.vec y),F.swap h,neg_mul,add_neg_cancel]

omit [Fintype I] in
theorem dPlane {g : Mat K N} (hg : D₂ g F.χ = 0) (A : Mat K N) :
    D₂ g (A * F.χ) = (g * A - A * g) * F.χ := by
  have k : F.χ * gᵀ = -(g * F.χ) := eq_neg_of_add_eq_zero_right hg
  rw [D₂,sub_mul,Matrix.mul_assoc A,Matrix.mul_assoc A,k,mul_neg,sub_eq_add_neg,Matrix.mul_assoc]

theorem dLetter [DecidableEq I] {x y : I → K} (h : F.dot x y = 0) (i : I) :
    D₂ (F.rotation x y) (F.P i) =
       (2*F.ν i*y i) • F.plane x - (2*F.ν i*x i) • F.plane y := by
  rw [P,F.dPlane (F.dChi h)]
  have b : F.rotation x y * F.E i - F.E i * F.rotation x y =
       (2*F.ν i*y i) • F.vec x - (2*F.ν i*x i) • F.vec y := by
    calc
      _ = F.vec x * (F.E i * F.vec y + F.vec y * F.E i) -
        (F.E i * F.vec x + F.vec x * F.E i) * F.vec y := by
          simp only [rotation,mul_add,add_mul,Matrix.mul_assoc]
          abel
      _ = _ := by rw [F.letter_anti,F.letter_anti,mul_smul_comm,mul_one,smul_mul_assoc,one_mul]
  rw [b,sub_mul,smul_mul_assoc,smul_mul_assoc,plane,plane]

theorem dPerpendicular [DecidableEq I] {x y : I → K} (h : F.dot x y = 0) (w : I → K)
    (hx : F.dot x w = 0) (hy : F.dot y w = 0) :
    D₂ (F.rotation x y) (F.plane w) = 0 := by
  have ix := F.swap hx
  have iy := F.swap hy
  rw [plane,F.dPlane (F.dChi h),rotation,←Matrix.mul_assoc (F.vec w),ix,neg_mul,
     Matrix.mul_assoc (F.vec x) (F.vec w),iy,mul_neg,neg_neg,
     Matrix.mul_assoc,sub_self,zero_mul]

end KSClifford.System
