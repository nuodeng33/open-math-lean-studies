import Mathlib.Tactic

namespace MF25.ReflectionSmallTail

/-- The nonzero tail has a nonzero leading coordinate, so cancellation is valid. -/
theorem tail_constraints {F : Type*} [Field F] [CharZero F] (s r c k l A : F)
    (hne : s ≠ 0 ∨ r ≠ 0) (h₁ : 2 * s * r = 0)
    (h₂ : r ^ 2 + 2 * s * c - k * s ^ 2 = 0)
    (h₃ : 2 * r * c + 2 * A * s * r - l * s ^ 2 = 0) :
    s ≠ 0 ∧ r = 0 ∧ 2 * c = k * s ∧ l = 0 := by
  have hs : s ≠ 0 := by
    intro hz
    have hr := hne.resolve_left (not_not.mpr hz)
    exact (pow_ne_zero 2 hr) (by simpa [hz] using h₂)
  have hr := (mul_eq_zero.mp h₁).resolve_left (mul_ne_zero two_ne_zero hs)
  subst r
  refine ⟨hs, rfl, ?_, ?_⟩
  · apply mul_left_cancel₀ hs
    linear_combination h₂
  · apply mul_right_cancel₀ (pow_ne_zero 2 hs)
    linear_combination -h₃

theorem remainder_identity {X : Type*} [CommRing X] (Y T V J R H d Q n : X)
    (hY : Y = T ^ 2 * V + T * J + R) (hH : H = T + d)
    (hQ : Q = T * V + J - d * V + n) :
    Y - H * Q = R - d * J + d ^ 2 * V - n * (T + d) := by
  rw [hY, hH, hQ]
  ring

theorem eliminate_p {X : Type*} [CommRing X] (P Q a F G p L M : X)
    (hP : P = a * F - p * L) (hQ : Q = a * G - p * M) :
    L * Q - M * P = a * (L * G - M * F) := by
  rw [hP, hQ]
  ring

#print axioms tail_constraints
#print axioms remainder_identity
#print axioms eliminate_p

end MF25.ReflectionSmallTail
