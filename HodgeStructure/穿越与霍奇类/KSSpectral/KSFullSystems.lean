import KSFullSeparation

/-!
The vector space of self-adjoint operators relative to a skew form
contains the orthogonal Clifford axes. Traces and conjugations are
calculated directly from the Clifford relations.
-/
namespace KSClifford
open Finset
open scoped Matrix

abbrev Mat (K N : Type*) := Matrix N N K
abbrev Tensor (K N : Type*) := N → N → N → N → K

structure System (K I N : Type*) [Field K] [Fintype N] [DecidableEq N] where
  χ : Mat K N
  dual : Mat K N
  inverse : χ * dual = 1
  inverse' : dual * χ = 1
  skew : χᵀ = -χ
  E : I → Mat K N
  ν : I → K
  nz : ∀ i, ν i ≠ 0
  sq : ∀ i, E i * E i = ν i • (1:Mat K N)
  anti : ∀ i j, i ≠ j → E i * E j = -(E j * E i)
  compat : ∀ i, (E i * χ)ᵀ = -(E i * χ)

namespace System

variable {K I N : Type*} [Field K] [Fintype N] [DecidableEq N]
variable (F : System K I N)

def P (i : I) := F.E i * F.χ

theorem recoverAxis (i : I) : F.P i * F.dual = F.E i := by
  rw [P,Matrix.mul_assoc,F.inverse,mul_one]

theorem skewP (i : I) : (F.P i)ᵀ = -F.P i := F.compat i

theorem skewDual : F.dualᵀ = -F.dual := by
  calc
    _ = F.dualᵀ * (F.χ * F.dual) := by rw [F.inverse,mul_one]
    _ = -(F.dualᵀ * F.χᵀ * F.dual) := by rw [F.skew,mul_neg,neg_mul,neg_neg,Matrix.mul_assoc]
    _ = _ := by rw [←Matrix.transpose_mul,F.inverse,Matrix.transpose_one,one_mul]

def good (A : Mat K N) := (F.dual * A)ᵀ = -(F.dual * A)

theorem adjoint (A : Mat K N) : F.good A ↔ Aᵀ * F.dual = F.dual * A := by
  rw [good,Matrix.transpose_mul,F.skewDual,mul_neg,neg_inj]

theorem goodE (i : I) : F.good (F.E i) := by
  rw [good,← F.recoverAxis i,Matrix.transpose_mul,Matrix.transpose_mul,
     F.skewDual,F.skewP]
  simp only [mul_neg,neg_mul,neg_neg,Matrix.mul_assoc]

theorem goodAdd {A B : Mat K N} (ha : F.good A) (hb : F.good B) : F.good (A+B) := by
  unfold good at *
  rw [mul_add,Matrix.transpose_add,ha,hb,neg_add]

theorem goodSub {A B : Mat K N} (ha : F.good A) (hb : F.good B) : F.good (A-B) := by
  unfold good at *
  rw [mul_sub,Matrix.transpose_sub,ha,hb,neg_sub']

theorem goodSmul (s : K) {A : Mat K N} (ha : F.good A) : F.good (s • A) := by
  unfold good at *
  rw [mul_smul_comm,Matrix.transpose_smul,ha,smul_neg]

theorem goodSum (f : I → Mat K N) (s : Finset I)
    (h : ∀ i, F.good (f i)) : F.good (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [good]
  | insert a s hn ih => rw [sum_insert hn]; exact F.goodAdd (h a) ih

def symmPart (A : Mat K N) : Mat K N := A - F.χ * (F.dual * A)ᵀ

theorem goodSymm (A : Mat K N) : F.good (F.symmPart A) := by
  rw [good,symmPart,mul_sub,←Matrix.mul_assoc,F.inverse',one_mul,Matrix.transpose_sub,
      Matrix.transpose_transpose,neg_sub]

theorem traceSymm (i : I) (A : Mat K N) :
    (F.E i * F.symmPart A).trace = 2 * (F.E i * A).trace := by
  have h : (F.P i * (F.dual * A)ᵀ).trace = -(F.E i * A).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, F.skewP,
        Matrix.trace_mul_comm, neg_mul, Matrix.trace_neg, ←Matrix.mul_assoc, F.recoverAxis]
  rw [symmPart,mul_sub,Matrix.trace_sub,←Matrix.mul_assoc,show F.E i * F.χ = F.P i by rfl,h]
  ring

def reflect (i : I) : Module.End K (Mat K N) where
  toFun A := (F.ν i)⁻¹ • (F.E i * A * F.E i)
  map_add' := by intro A B; simp only [add_mul,mul_add,smul_add]
  map_smul' := by
    intro t A
    simp only [mul_smul_comm,smul_mul_assoc,RingHom.id_apply]
    rw [smul_comm]

theorem reflectApply (i : I) (A : Mat K N) :
    F.reflect i A = (F.ν i)⁻¹ • (F.E i * A * F.E i) := rfl

theorem reflectGood (i : I) {A : Mat K N} (ha : F.good A) : F.good (F.reflect i A) := by
  have hi := (F.adjoint _).mp (F.goodE i)
  apply F.goodSmul
  rw [F.adjoint,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.mul_assoc,
      Matrix.mul_assoc,hi,←Matrix.mul_assoc Aᵀ,(F.adjoint _).mp ha,←Matrix.mul_assoc (F.E i)ᵀ,←Matrix.mul_assoc (F.E i)ᵀ,hi]
  simp only [Matrix.mul_assoc]

theorem reflectTrace (i : I) (A B : Mat K N) :
    (A * F.reflect i B).trace = (F.reflect i A * B).trace := by
  simp only [reflectApply,mul_smul_comm,smul_mul_assoc,Matrix.trace_smul]
  rw [←Matrix.mul_assoc A,Matrix.trace_mul_comm _ (F.E i)]
  simp only [Matrix.mul_assoc]

theorem involutions (i : I) (A : Mat K N) : F.reflect i (F.reflect i A) = A := by
  have h : F.E i * (F.E i * A * F.E i) * F.E i =
      (F.E i * F.E i) * A * (F.E i * F.E i) := by simp only [Matrix.mul_assoc]
  rw [F.reflectApply i A,map_smul,F.reflectApply,h,F.sq,smul_mul_assoc,one_mul,mul_smul_comm,
     mul_one,inv_smul_smul₀ (F.nz i),inv_smul_smul₀ (F.nz i)]

theorem commuting (i j : I) (A : Mat K N) :
    F.reflect i (F.reflect j A) = F.reflect j (F.reflect i A) := by
  by_cases h : i = j
  · subst j
    rfl
  have c (i j : I) : F.reflect i (F.reflect j A) =
     ((F.ν i)⁻¹ * (F.ν j)⁻¹) • ((F.E i * F.E j) * A * (F.E j * F.E i)) := by
    simp only [reflectApply,mul_smul_comm,smul_mul_assoc,smul_smul,Matrix.mul_assoc]
  rw [c,c,mul_comm (F.ν i)⁻¹ (F.ν j)⁻¹,F.anti i j h]
  simp only [neg_mul,mul_neg]

end System
end KSClifford
