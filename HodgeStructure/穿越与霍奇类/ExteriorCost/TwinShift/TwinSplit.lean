import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Polynomial
namespace TwinShift
variable {R : Type*} [CommRing R]

theorem coeff₀ (a b : R[X]) :
    (a*b).coeff 0 = a.coeff 0*b.coeff 0 := by
  simp [Polynomial.coeff_zero_eq_eval_zero]

theorem coeff₁ (a b : R[X]) :
    (a*b).coeff 1 = a.coeff 0*b.coeff 1 + a.coeff 1*b.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.coeff i * b.coeff j)]
  norm_num [Finset.sum_range_succ]

noncomputable def cut (n : ℕ) (f : R[X]) := f %ₘ X^(n+1)
noncomputable def spill (n : ℕ) (f : R[X]) := -X*(f /ₘ X^(n+1))

theorem synth (n : ℕ) (f : R[X]) :
    cut n f - spill n f * X^n = f := by
  unfold cut spill
  convert Polynomial.modByMonic_add_div f (X^(n+1)) using 1
  ring

theorem deg [Nontrivial R] (n : ℕ) (f : R[X]) (hf : f.natDegree ≤ 2*n+1) :
    (cut n f).natDegree ≤ n ∧ (spill n f).natDegree ≤ n+1 := by
  have nn : (X^(n+1):R[X]) ≠ 1 := by
    intro h
    have eq := congrArg Polynomial.natDegree h
    rw [natDegree_X_pow,natDegree_one] at eq
    omega
  constructor
  · have b := Polynomial.natDegree_modByMonic_lt f (monic_X_pow (n+1)) nn
    rw [natDegree_X_pow] at b
    exact Nat.le_of_lt_succ b
  · unfold spill
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_neg, natDegree_X, natDegree_divByMonic _ (monic_X_pow _),
      natDegree_X_pow]
    omega

theorem sides (n : ℕ) (hn : 0<n) (f : R[X]) :
    (cut n f).coeff 0 = f.coeff 0 ∧ (cut n f).coeff 1 = f.coeff 1 ∧
    (spill n f).coeff 0 = 0 ∧ (X^n:R[X]).coeff 0 = 0 := by
  have hs : (spill n f).coeff 0 = 0 := by simp [spill]
  have hx : (X^n:R[X]).coeff 0 = 0 := by simp [coeff_X_pow, Nat.ne_of_lt hn]
  have eq := synth n f
  refine ⟨?_,?_,hs,hx⟩
  · simpa [coeff₀,hs,hx] using congrArg (fun w => w.coeff 0) eq
  · simpa [coeff₁,hs,hx] using congrArg (fun w => w.coeff 1) eq

end TwinShift
