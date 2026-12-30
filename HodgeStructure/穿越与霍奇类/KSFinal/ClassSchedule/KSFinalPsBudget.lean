import KSFinalPsSigned
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

namespace KSFinal
namespace ClassSchedule

/-- One schedule works without knowing the constants in the incidence bound.
The extra factorial pays for eventual common ramification. -/
def depth (D m : ℕ) : ℕ := m.factorial * 2 ^ ((m + 1) ^ (D + 1))

theorem covers {e m : ℕ} (he : 0 < e) (hm : e ≤ m) : e ∣ m.factorial :=
  Nat.dvd_factorial he hm

theorem exponent_le {a C D m : ℕ} (h : a * C ≤ m + 1) :
    a * (C * (m+1)^D) ≤ (m+1)^(D+1) := by
  rw [← Nat.mul_assoc, pow_succ']
  exact Nat.mul_le_mul_right _ h

theorem contact_le {a C D m B : ℕ} (hB : B ≤ 2 ^ a) (h : a * C ≤ m + 1) :
    m.factorial * B ^ (C * (m+1)^D) ≤ depth D m := by
  have hp := Nat.pow_le_pow_left hB (C * (m+1) ^ D)
  rw [← pow_mul] at hp
  exact Nat.mul_le_mul_left _ <| hp.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (exponent_le h))

theorem past_contact {C D m B : ℕ} (h : B * C ≤ m) :
    m.factorial * B ^ (C * (m+1)^D) < depth D m + 1 := by
  have hB : B ≤ 2 ^ B := (Nat.lt_two_pow_self).le
  exact Nat.lt_succ_of_le (contact_le hB (h.trans (Nat.le_succ _)))

end ClassSchedule
end KSFinal
