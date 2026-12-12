import Mathlib.Tactic

namespace MF25.ReflectionConstant

/-- In the constant direction, the linear relation cancels the odd term. -/
theorem cd0_identity {A : Type*} [CommRing A] (C D E V R T p U : A)
    (h : C * (E - D) + V = p * D + T) :
    C * (D + U) * (E - U) + (V - p * U) * (D + U) + (R - T * U) =
      (C + p) * D ^ 2 + T * D + R - U ^ 2 * (C + p) := by
  linear_combination (D + U) * h

/-- The quadratic is separable and neither of the two auxiliary linear
forms vanishes at either root, also after extending the field. -/
theorem quadratic_nonvanishing {F : Type*} [Field F] [CharZero F] (H : F)
    (h : 48 * H ^ 2 - 120 * H + 35 = 0) :
    96 * H - 120 ≠ 0 ∧ 540 * H - 175 ≠ 0 ∧ 228 * H - 77 ≠ 0 := by
  have aux (a b : F) (hne : 48 * b ^ 2 - 120 * a * b + 35 * a ^ 2 ≠ 0) :
      a * H - b ≠ 0 := by
    intro he
    apply hne
    linear_combination a ^ 2 * h - (48 * (a * H + b) - 120 * a) * he
  exact ⟨aux 96 120 (by norm_num), aux 540 175 (by norm_num), aux 228 77 (by norm_num)⟩

open Polynomial

/-- The univariate local multiplicity of a cubic times a unit at the origin. -/
theorem cubic_multiplicity {F : Type*} [Field F] (u : F[X]) (hu : u.eval 0 ≠ 0) :
    rootMultiplicity 0 (X ^ 3 * u) = 3 := by
  have h : u ≠ 0 := by
    intro he
    exact hu (by simp [he])
  have hn : ¬ IsRoot u 0 := hu
  simpa only [map_zero, sub_zero, rootMultiplicity_eq_zero hn, zero_add, mul_comm] using
    (rootMultiplicity_mul_X_sub_C_pow (a := 0) (n := 3) h)

theorem degree_count : (7 * 8 * 9 * 13 - 2 * 12 * 3 : ℕ) = 24 * 270 := by
  norm_num

#print axioms cd0_identity
#print axioms quadratic_nonvanishing
#print axioms cubic_multiplicity
#print axioms degree_count

end MF25.ReflectionConstant
