import Mathlib.Tactic

namespace MF25.ReflectionWindow

/-- Both branches of the quartic window force the same coefficient relation. -/
theorem window_vanishing {X : Type*} [Field X] [CharZero X]
    (A B k l χ q a F G J : X) :
    let K := A - 2 * k
    let L := B - 2 * l
    let h := χ - A * l - B * k + 2 * k * l
    K = 2 * q * F → L = 2 * q * G → h + l * K + k * L = 2 * q * J →
    (1 - q * a) * F = 0 → (1 - q * a) * G = 0 →
    -J - k * G - l * F + q * a * (J + (A - k) * G + (B - l) * F) = 0 →
    q * a * h = 0 →
    h = 0 ∧ K * L = 0 ∧ 24 * h - 15 * K * L = 0 := by
  intro K L h hK hL hJ hF hG he hh
  have both : h = 0 ∧ K * L = 0 := by
    by_cases ha : q * a = 1
    · rw [ha, one_mul] at hh he
      have hcross : K * G + L * F = 0 := by
        unfold K L
        linear_combination he
      refine ⟨hh, ?_⟩
      linear_combination q * hcross + L / 2 * hK + K / 2 * hL
    · have hn : 1 - q * a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
      have hf := (mul_eq_zero.mp hF).resolve_left hn
      have hg := (mul_eq_zero.mp hG).resolve_left hn
      rw [hf, mul_zero] at hK
      rw [hg, mul_zero] at hL
      have hj : J = 0 := by
        apply (mul_eq_zero.mp (show (1 - q * a) * J = 0 from ?_)).resolve_left hn
        rw [hf, hg] at he
        linear_combination -he
      rw [hK, hL, hj] at hJ
      exact ⟨by simpa using hJ, by rw [hK, zero_mul]⟩
  exact ⟨both.1, both.2, by rw [both.1, mul_assoc 15 K L, both.2]; ring⟩

theorem coefficient_identity {X : Type*} [CommRing X] (A B k l χ Y30 Y29 Y27 : X)
    (h30 : Y30 = 3 * A + 2 * k) (h29 : Y29 = 3 * B + 2 * l)
    (h27 : Y27 = 3 * χ + 2 * (A * l + B * k) +
      2 * (A * (B + l) + B * (A + k) + (A + k) * (B + l))) :
    8 * Y27 - 7 * Y30 * Y29 =
      24 * (χ - A * l - B * k + 2 * k * l) - 15 * (A - 2 * k) * (B - 2 * l) := by
  rw [h27, h30, h29]
  ring

#print axioms window_vanishing
#print axioms coefficient_identity

end MF25.ReflectionWindow
