import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace MF25.ReflectionBalancedConic

/-- The identity follows by multiplying the substituted equation by -2. -/
theorem completed_square {K : Type*} [CommRing K] (h d x : K)
    (hh : h = 5 - 6*d - 3*x)
    (he : 10*h*d + 5*h*x - 45*h + 30*d^2 + 30*d*x - 50*d + 5*x^2 - 25*x - 3 = 0) :
    5 * (3 * (2*d + x - 9)^2 + x^2) = 759 := by
  rw [hh] at he
  linear_combination -2 * he

/-- First reduce the original equation, then cancel one factor of five
and reduce again. -/
theorem divisible (P Q R : ℤ) (he : 5 * (3 * P^2 + Q^2) = 759 * R^2) :
    (5 : ℤ) ∣ P ∧ (5 : ℤ) ∣ Q ∧ (5 : ℤ) ∣ R := by
  have first : ∀ r : ZMod 5, 0 = 759 * r^2 → r = 0 := by decide
  have hr : (5 : ℤ) ∣ R := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd R 5).mp
    apply first
    have h := congrArg (fun t : ℤ => (t : ZMod 5)) he
    push_cast at h
    rw [show (5 : ZMod 5) = 0 by decide, zero_mul] at h
    exact h
  obtain ⟨r, hR⟩ := hr
  rw [hR] at he
  have hred : 3 * P^2 + Q^2 = 5 * (759 * r^2) := by
    apply mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0)
    linear_combination he
  have second : ∀ p q : ZMod 5, 3 * p^2 + q^2 = 0 → p = 0 ∧ q = 0 := by decide
  have hpq := second P Q (by
    have h := congrArg (fun t : ℤ => (t : ZMod 5)) hred
    push_cast at h
    rw [show (5 : ZMod 5) = 0 by decide, zero_mul] at h
    exact h)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd P 5).mp hpq.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd Q 5).mp hpq.2, ⟨r, hR⟩⟩

theorem no_primitive_solution :
    ¬ ∃ P Q R : ℤ, 5 * (3 * P^2 + Q^2) = 759 * R^2 ∧
      ¬ ((5 : ℤ) ∣ P ∧ (5 : ℤ) ∣ Q ∧ (5 : ℤ) ∣ R) := by
  rintro ⟨P, Q, R, he, hn⟩
  exact hn (divisible P Q R he)

#print axioms completed_square
#print axioms divisible
#print axioms no_primitive_solution

end MF25.ReflectionBalancedConic
