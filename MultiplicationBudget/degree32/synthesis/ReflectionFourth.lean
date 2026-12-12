import Mathlib.Tactic

namespace MF25.ReflectionFourth

/-- The quotient correction is independent of the original remainder R and Y. -/
theorem quotient_correction {X : Type*} [CommRing X] (T M V L D t n δ Q P q : X)
    (hT : T = M * V + L) (hD : D = T + t * M + n) (hδ : δ = t * M + n)
    (hQ : Q = T * V + P - δ * V + q) :
    Q - D * (V - 2 * t) = P - 2 * n * V + 2 * t * L + 2 * t * δ + q := by
  rw [hQ, hD, hδ, hT]
  ring

/-- Rows eleven and seven alone determine the product α u. -/
theorem seventh_row {X : Type*} [CommRing X] (P11 P7 u α h A B C s r H k l G F : X)
    (h11 : P11 - 2 * u = α * h)
    (h7 : P7 - 2 * (C * u + B * s + A * r) =
      α * (C * h - H - u - (A - k) * G - (B - l) * F)) :
    α * u = P11 * C - P7 + 2 * B * s + 2 * A * r - α * H -
      α * (A - k) * G - α * (B - l) * F := by
  linear_combination h7 - C * h11

/-- Rows nine and ten eliminate G and F without dividing by α. -/
theorem seventh_row_eliminated {X : Type*} [CommRing X]
    (P11 P10 P9 P7 u α h A B C s r H k l G F : X)
    (h11 : P11 - 2 * u = α * h)
    (h10 : P10 - 2 * s = -α * F)
    (h9 : P9 - 2 * (r + A * u) = α * (A * h - G))
    (h7 : P7 - 2 * (C * u + B * s + A * r) =
      α * (C * h - H - u - (A - k) * G - (B - l) * F)) :
    α * u = P11 * C - P7 + 2 * l * s + 2 * k * r - α * H +
      (A - k) * (P9 - A * P11) + (B - l) * P10 := by
  linear_combination h7 - C * h11 - (A - k) * (h9 - A * h11) - (B - l) * h10

#print axioms quotient_correction
#print axioms seventh_row
#print axioms seventh_row_eliminated

end MF25.ReflectionFourth
