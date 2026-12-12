import Mathlib.Tactic

namespace MF25.EighthNormal

theorem normal_nonzero {F : Type*} [Field F] [CharZero F] (k a b r : F)
    (hk : 3 * k = a) (hb : b = 2 * a * r - 3 * r ^ 2) (hd : 3 * b ≠ a ^ 2) :
    k + 2 * r - a ≠ 0 := by
  intro hz
  have ha : a = 3 * r := by linear_combination (hk - 3 * hz) / 2
  apply hd
  rw [hb, ha]
  ring

theorem square_factor_nonzero {F : Type*} [Field F] [CharZero F] (a r b : F) :
    let S := 3 * r ^ 2 - 2 * a * r + b
    S ≠ 0 → a ≠ 0 → 2 * a * S ^ 2 ≠ 0 := by
  intro S hS ha
  exact mul_ne_zero (mul_ne_zero two_ne_zero ha) (pow_ne_zero 2 hS)

/-- The mixed equation rules out nonzero directions on opposite coordinate axes. -/
theorem bilinear_directions {F : Type*} [Field F] (A B C T u v x y : F)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (h₁ : u * x * A = 0) (h₂ : u * x * T + v * y * B = 0)
    (h₃ : (u * y + v * x) * C = 0) :
    (u = 0 ∧ v = 0) ∨ (x = 0 ∧ y = 0) := by
  have hux := (mul_eq_zero.mp h₁).resolve_right hA
  rw [hux, zero_mul, zero_add] at h₂
  have hvy := (mul_eq_zero.mp h₂).resolve_right hB
  have hmix := (mul_eq_zero.mp h₃).resolve_right hC
  by_cases hu : u = 0
  · rw [hu, zero_mul, zero_add] at hmix
    by_cases hv : v = 0
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨(mul_eq_zero.mp hmix).resolve_left hv, (mul_eq_zero.mp hvy).resolve_left hv⟩
  · have hx := (mul_eq_zero.mp hux).resolve_left hu
    rw [hx, mul_zero, add_zero] at hmix
    exact Or.inr ⟨hx, (mul_eq_zero.mp hmix).resolve_left hu⟩

#print axioms normal_nonzero
#print axioms square_factor_nonzero
#print axioms bilinear_directions

end MF25.EighthNormal
