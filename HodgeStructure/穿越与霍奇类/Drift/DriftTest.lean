import DriftCoordinate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
noncomputable section
namespace MovingPole
open Matrix
variable {A B : Type*} [CommRing A] [CommRing B]

def term (u t : A) : ℕ → A
  | 0 => 1
  | 1 => u
  | n+2 => u*term u t (n+1)-t*term u t n

theorem mapped (φ : A →+* B) (u t : A) (n : ℕ) :
    φ (term u t n) = term (φ u) (φ t) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [term]
  | one => simp [term]
  | more n ha hb => simp only [term,map_sub,map_mul,ha,hb]

theorem atZero (u : A) (n : ℕ) : term u 0 n = u^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [term]
  | one => simp [term]
  | more n _ hb => rw [term,hb,zero_mul,sub_zero,pow_succ' u (n+1)]

theorem gap (u t : A) (n : ℕ) :
    term u t (n+2)*term u t n - term u t (n+1)^2 = -t^(n+1) := by
  induction n with
  | zero => simp [term]; ring
  | succ n ih =>
    rw [pow_succ t (n+1),← neg_mul,← ih]
    simp only [term]
    ring

def mat (u t : A) : Matrix (Fin 2) (Fin 2) A := !![u,-t;1,0]
def pair (u t : A) (n : ℕ) : Fin 2 → A := ![term u t (n+1),term u t n]

theorem step (u t : A) (n : ℕ) :
    mat u t *ᵥ pair u t n = pair u t (n+1) := by
  funext i
  fin_cases i <;> simp [mat,pair,mulVec,dotProduct,Fin.sum_univ_two,term,sub_eq_add_neg]

theorem matchesAt (u t : A) (n : ℕ) (ht : t^(n+1) = 0) :
    Parallel (mat u t) (pair u t n) 1 := by
  unfold Parallel
  rw [step]
  funext i
  have h := gap u t n
  rw [ht,neg_zero,sub_eq_zero] at h
  fin_cases i <;> simp [pair]
  · rw [mul_comm (term u t n),h,pow_two]
  · rw [mul_comm]

end MovingPole
