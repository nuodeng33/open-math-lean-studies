module

public import StagesB.Support
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Dividing out the moving sign coordinate involves only a shift of
coefficients. The parameter-zero specialization is defined without inversion. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial
noncomputable section
set_option maxHeartbeats 900000

variable {R : Type} [CommRing R]

def strip (j : ℕ) (p : R[X]) : R[X] := if j % 2 = 0 then p else divX p

lemma strip_zero (j : ℕ) (p : R[X]) : (strip j p).eval 0 = p.coeff (j % 2) := by
  rw [←coeff_zero_eq_eval_zero,strip]
  split
  · next h => rw [h]
  next h =>
    rw [coeff_divX,show j%2 = 1 by omega]

lemma strip_exact {j : ℕ} {p : R[X]} (h : j%2 = 1 → p.coeff 0 = 0) :
    X^(j%2)*strip j p = p := by
  unfold strip
  split
  · next he => rw [he,pow_zero,one_mul]
  next he =>
    have hi : j%2 = 1 := by omega
    have hx := X_mul_divX_add p
    rw [h hi,map_zero,add_zero] at hx
    rwa [hi,pow_one]

lemma strip_eval {j : ℕ} {p : R[X]} (h : j%2 = 1 → p.coeff 0 = 0) (t : R) :
    t^(j%2) * (strip j p).eval t = p.eval t := by
  have e := congrArg (Polynomial.eval t) (strip_exact h)
  rwa [eval_mul,eval_pow,eval_X] at e

lemma first_zero {j : ℕ} {p : Two R} (h : Supported j p) (he : j%2 = 1) :
    p.coeff 0 = 0 := by
  ext b
  rw [coeff_zero]
  by_contra hn
  have hh := h 0 b hn
  omega

lemma second_zero {j : ℕ} {p : Two R} (h : Supported j p) (he : (j/2)%2 = 1) :
    (p.coeff (j%2)).coeff 0 = 0 := by
  by_contra hn
  have hh := h (j%2) 0 hn
  omega

lemma odd_support {j : ℕ} {p : Two R} (h : Supported j p) (a b : ℕ)
    (he : a%2 ≠ j%2) : (p.coeff a).coeff b = 0 := by
  by_contra hn
  have hh := h a b hn
  omega

lemma quarter_support {j : ℕ} {p : Two R} (h : Supported j p) (b : ℕ)
    (he : b%2 ≠ (j/2)%2) : (p.coeff (j%2)).coeff b = 0 := by
  by_contra hn
  have hh := h (j%2) b hn
  omega

end
end MultiplicationBudget.StagesB
