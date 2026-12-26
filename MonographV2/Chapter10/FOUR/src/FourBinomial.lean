import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
open Polynomial
namespace MF01.FourBoundary

noncomputable def leadingH (a : ℝ) : ℝ[X] :=
  (X + C (-a)) ^ 8 + C (8*a) * (X + C (-a)) ^ 7

theorem leadingH_coefficients (a : ℝ) :
    (leadingH a).coeff 6 = -28*a^2 ∧
    (leadingH a).coeff 5 = 112*a^3 ∧
    (leadingH a).coeff 3 = 224*a^5 := by
  simp only [leadingH, coeff_add, coeff_C_mul, coeff_X_add_C_pow]
  norm_num [Nat.choose]
  constructor
  · ring
  constructor <;> ring

theorem leading_alpha (a : ℝ) :
    (leadingH a).coeff 3 -
      (leadingH a).coeff 6 * (leadingH a).coeff 5 / 2 = 1792*a^5 := by
  obtain ⟨h6,h5,h3⟩ := leadingH_coefficients a
  rw [h6,h5,h3]
  ring

theorem leading_K (a k : ℝ) :
    (C k * (X + C (-a)) ^ 5 : ℝ[X]).coeff 3 = 10*a^2*k ∧
    (C k * (X + C (-a)) ^ 5 : ℝ[X]).coeff 5 = k := by
  simp only [coeff_C_mul, coeff_X_add_C_pow]
  norm_num [Nat.choose]
  ring

theorem leading_z (a k : ℝ) :
    (C k * (X + C (-a)) ^ 5 : ℝ[X]).coeff 3 -
      (leadingH a).coeff 6 *
        (C k * (X + C (-a)) ^ 5 : ℝ[X]).coeff 5 / 2 = 24*a^2*k := by
  obtain ⟨h3,h5⟩ := leading_K a k
  rw [h3,h5,(leadingH_coefficients a).1]
  ring
#print axioms leadingH_coefficients
#print axioms leading_alpha
#print axioms leading_K
#print axioms leading_z
end MF01.FourBoundary
