import SixthRatDirectDiv

namespace MF25.ReflectionSixthPacket.RatJet
variable {A : Type} [CommRing A] [Algebra ℚ A]
theorem checked_sub (n : ℕ) (x : ℕ → A) (p q r : RP)
    (h : mergeRat p (negRat q) = r) :
    evalR n x p - evalR n x q = evalR n x r := by
  rw [←h,evalR_merge,evalR_neg,sub_eq_add_neg]

theorem checked_add (n : ℕ) (x : ℕ → A) (p q r : RP)
    (h : mergeRat p q = r) :
    evalR n x p + evalR n x q = evalR n x r := by
  rw [←h,evalR_merge]

theorem checked_scale (n : ℕ) (x : ℕ → A) (p r : RP) (c : ℚ)
    (h : scaleRat c p = r) :
    algebraMap ℚ A c * evalR n x p = evalR n x r := by
  rw [←h,evalR_scale]
end MF25.ReflectionSixthPacket.RatJet

namespace MultiplicationBudget.BRowBridge
open Polynomial
variable {A : Type} [CommRing A]

theorem slotPoly_add_at (x y : List A) (c : A) (k n : ℕ)
    (hx : x.length ≤ n) (hy : y.length ≤ n) (hk : k < n)
    (h : ∀ i < n, y.getD i 0 = x.getD i 0 + (if k=i then c else 0)) :
    slotPoly y = slotPoly x + C c * X^k := by
  ext i
  rw [slotPoly_coeff,coeff_add,slotPoly_coeff,coeff_C_mul_X_pow]
  by_cases hi : i < n
  · simpa only [eq_comm] using h i hi
  rw [List.getD_eq_default _ _ (show y.length ≤ i by omega),
    List.getD_eq_default _ _ (show x.length ≤ i by omega)]
  simp [show i ≠ k by omega]

#print axioms slotPoly_add_at
end MultiplicationBudget.BRowBridge
