import TiltInverseSeed

namespace TiltInverse

open LinearMap

theorem raw (z : ℚ) (n i : ℕ) :
    top z n (i+2)-2*z*top z n (i+1)+z^2*top z n i = (1-z)*bottom z n := by
  unfold top bottom
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_add]
  ring

theorem step {z : ℚ} (hz : z ≠ 0) (ho : z ≠ 1) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    coeff z n (i+2)-2*z*coeff z n (i+1)+z^2*coeff z n i = 1-z := by
  have hh := denom hz ho hn
  unfold coeff
  rw [← mul_div_assoc,← sub_div,← mul_div_assoc,← add_div,raw,mul_div_cancel_right₀ _ hh]

end TiltInverse
