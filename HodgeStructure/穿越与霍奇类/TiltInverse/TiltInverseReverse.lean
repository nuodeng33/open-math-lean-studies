import TiltInverseSeries

namespace TiltInverse

open LinearMap

theorem reversed_top (z : ℚ) (a b : ℕ) :
    top z (a+b) a =
      z^a * ((a : ℚ)*(z^b-1) - (b : ℚ)*z^b*(z^a-1)) := by
  unfold top
  rw [Nat.cast_add,pow_add]
  ring

theorem if_zero {z : ℚ} {a b : ℕ} (hz : z ≠ 0) (ho : z ≠ 1)
    (ha : 0 < a) (h : coeff z (a+b) a = 0) :
    (b : ℚ)*z^b*(z^a-1) = (a : ℚ)*(z^b-1) := by
  have hh := denom hz ho (show 0 < a+b by omega)
  unfold coeff at h
  have h' := (div_eq_iff hh).mp h
  rw [zero_mul,reversed_top] at h'
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (pow_ne_zero a hz))).symm

end TiltInverse
