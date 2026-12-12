import Mathlib.Tactic

namespace MF25.ReflectionRatio

/-- Cross multiplication needs only the nonvanishing of F. -/
theorem ratio {X : Type*} [Field X] (A B k l F G : X) :
    let K := A - 2 * k
    let L := B - 2 * l
    F ≠ 0 → K * G = L * F → k * G = l * F →
    K * (3 * B + 2 * l) = L * (3 * A + 2 * k) := by
  intro K L hF hK hk
  apply mul_right_cancel₀ hF
  unfold K L at *
  linear_combination 8 * k * hK - 8 * (A - 2 * k) * hk

/-- Combine the ratio with the degree-27 equation without cancelling K or L. -/
theorem squared_ratio {X : Type*} [Field X] (A B k l F G Z : X) :
    let K := A - 2 * k
    let L := B - 2 * l
    F ≠ 0 → K * G = L * F → k * G = l * F →
    8 * Z - 7 * (3 * A + 2 * k) * (3 * B + 2 * l) = -15 * K * L →
    15 * (3 * B + 2 * l) * K ^ 2 =
      (7 * (3 * A + 2 * k) * (3 * B + 2 * l) - 8 * Z) * (3 * A + 2 * k) := by
  intro K L hF hK hk hz
  have hr : K * (3 * B + 2 * l) = L * (3 * A + 2 * k) := ratio A B k l F G hF hK hk
  linear_combination 15 * K * hr + (3 * A + 2 * k) * hz

/-- Keeping the factor two allows arbitrary characteristic and zero divisors. -/
theorem twice_tail {X : Type*} [CommRing X] (s r t a F G k l c : X)
    (hs : 2 * s = a * F) (hr : 2 * r = a * G) :
    2 * (s * (2 * r * c - t ^ 2 * G - l * s ^ 2) -
      r * (2 * s * c - t ^ 2 * F - k * s ^ 2 + r ^ 2)) =
      2 * ((k * r - l * s) * s ^ 2 - r ^ 3) := by
  linear_combination t ^ 2 * F * hr - t ^ 2 * G * hs

theorem tail {X : Type*} [Field X] [CharZero X] (s r t a F G k l c : X)
    (hs : 2 * s = a * F) (hr : 2 * r = a * G) :
    s * (2 * r * c - t ^ 2 * G - l * s ^ 2) -
      r * (2 * s * c - t ^ 2 * F - k * s ^ 2 + r ^ 2) =
      (k * r - l * s) * s ^ 2 - r ^ 3 :=
  mul_left_cancel₀ two_ne_zero (twice_tail s r t a F G k l c hs hr)

#print axioms ratio
#print axioms squared_ratio
#print axioms twice_tail
#print axioms tail

end MF25.ReflectionRatio
