import Mathlib.Tactic

namespace MF25.ATenSpecial

variable {K : Type*} [Field K]

/-- Only the relation A = P6/T is needed to clear the denominator. -/
theorem clear_denominator (P6 A B T U p q j h c : K) (ht : T ≠ 0)
    (ha : A = P6/T) (hc : c = j - (q-h)*p + U + (2*B-q+h)*A) :
    T*c = (j - (q-h)*p + U)*T + (2*B-q+h)*P6 := by
  have he := (eq_div_iff ht).mp ha
  linear_combination T*hc + (2*B-q+h)*he

theorem corrected_chi [CharZero K] (d t n A B p q j E b chi : K) (ht : t ≠ 0) (hn : n ≠ 0)
    (hb : B = q - 2*b + E/(2*n))
    (hc : chi = j - (q-b)*p + (q-2*b-B)*d/t + (2*B-q+b)*A) :
    chi = (q-3*b+E/n)*A + j - (q-b)*p - d*E/(2*n*t) := by
  rw [hc, hb]
  field_simp
  ring

theorem residual_identity (d j p q J v r : K) (hd : d ≠ 0)
    (hj : J = v - d*j + d*p*q - q*r) :
    j - p*q + J/d = (v-q*r)/d := by
  rw [hj]
  field_simp
  ring

theorem sign_cases (t s a n : ℤ) (ht : t = 1 ∨ t = -1)
    (hs : s = 1 ∨ s = -1) (ha : a = 1 ∨ a = -1)
    (he : 2*n = -2*t - 3*s + a*t*s) :
    (n = 0 ↔ t = -s ∧ a = t) ∧ (t = s → 2 ≤ |n|) := by
  have hpos := le_abs_self n
  have hneg := neg_le_abs n
  rcases ht with rfl | rfl <;> rcases hs with rfl | rfl <;> rcases ha with rfl | rfl <;>
    norm_num at he ⊢ <;> omega

theorem count : (10*2 + 6*2 + 3*5 + 2 : ℕ) = 49 := by decide

end MF25.ATenSpecial
