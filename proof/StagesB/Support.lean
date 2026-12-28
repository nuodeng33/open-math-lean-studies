module

public import StagesB.Grade

/-! An outer exponent records the first reversal, and an inner exponent
records the second. Their total weighted degree determines the output class. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial
noncomputable section
set_option maxHeartbeats 1000000

variable {R : Type} [CommRing R]

abbrev Two (R : Type) [CommRing R] := Polynomial (Polynomial R)

def Supported (j : ℕ) (p : Two R) :=
  ∀ a b : ℕ, (p.coeff a).coeff b ≠ 0 → (a+2*b) % 4 = j % 4

lemma supported_single (x : R) (a b j : ℕ) (h : (a+2*b) % 4 = j % 4) :
    Supported j (C (C x * X^b) * X^a) := by
  intro k m hn
  rw [coeff_C_mul,coeff_X_pow] at hn
  by_cases e : k = a
  · rw [ite_eq_left e,mul_one,coeff_C_mul,coeff_X_pow] at hn
    by_cases f : m = b
    · rwa [e,f]
    rw [ite_eq_right f,mul_zero] at hn
    contradiction
  rw [ite_eq_right e,mul_zero,coeff_zero] at hn
  contradiction

lemma supported_mul {i j : ℕ} {p q : Two R} (hp : Supported i p) (hq : Supported j q) :
    Supported (i+j) (p*q) := by
  intro a b hn
  by_contra he
  apply hn
  rw [coeff_mul,finsetSum_coeff]
  refine Finset.sum_eq_zero fun t ht => ?_
  have ha : t.1+t.2 = a := Finset.mem_antidiagonal.mp ht
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun u hu => ?_
  have hb : u.1+u.2 = b := Finset.mem_antidiagonal.mp hu
  by_cases h₁ : (p.coeff t.1).coeff u.1 = 0
  · rw [h₁,zero_mul]
  by_cases h₂ : (q.coeff t.2).coeff u.2 = 0
  · rw [h₂,mul_zero]
  have hi := hp _ _ h₁
  have hj := hq _ _ h₂
  omega

def weights (R : Type) [CommRing R] : Grade (Two R) where
  pure := Supported
  zero _ _ _ hn := by simp at hn
  one := by simpa using supported_single (1:R) 0 0 0 rfl
  add := by
    intro j p q hp hq a b hn
    rw [coeff_add,coeff_add] at hn
    by_cases h : (p.coeff a).coeff b = 0
    · rw [h,zero_add] at hn
      exact hq a b hn
    exact hp a b h
  neg := by
    intro j p hp a b hn
    rw [coeff_neg,coeff_neg,neg_ne_zero] at hn
    exact hp a b hn
  mul := supported_mul
  period := by
    intro i j p h hp a b hn
    exact (hp a b hn).trans h

end
end MultiplicationBudget.StagesB
