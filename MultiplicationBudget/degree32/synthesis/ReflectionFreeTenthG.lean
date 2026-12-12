import Mathlib.Tactic

namespace MF25.ReflectionFreeTenthG

variable {K : Type*} [Field K] [CharP K 31]

set_option maxHeartbeats 3000000 in
/-- Eliminate t without dividing by the leading coefficient of the linear relation. -/
theorem octic (A d t : K)
    (hf : 22*A^4 + 18*A^3*d + 6*A^2*d^2 + 4*A^2*t + 6*A*d^3 +
      18*A*d*t + 7*d^4 + 25*d^2*t + 28*t^2 = 0)
    (hg : 23*A^4 + 7*A^3*d + 28*A^2*d^2 + 27*A*d^3 + 9*A*d*t +
      25*d^4 + 9*d^2*t + 22*t^2 = 0) :
    3 * A ^ 8 - 14 * A ^ 7 * d - 5 * A ^ 6 * d ^ 2 - 9 * A ^ 5 * d ^ 3 + 8 * A ^ 4 * d ^ 4 - 14 * A ^ 3 * d ^ 5 - 8 * A ^ 2 * d ^ 6 + 4 * A * d ^ 7 - 9 * d ^ 8 = 0 := by
  have h31 : (31 : K) = 0 := by simpa using CharP.cast_eq_zero K 31
  let P := -5 * A ^ 2 - 11 * A * d - 12 * d ^ 2
  let Q := -5 * A ^ 4 + 14 * A ^ 3 * d - A ^ 2 * d ^ 2 - 4 * A * d ^ 3 + 12 * d ^ 4
  have hl : P * t + Q = 0 := by
    unfold P Q
    linear_combination 22 * hf - 28 * hg -
      ((3 * A ^ 2 + 5 * A * d + 10 * d ^ 2) * t + (-5 * A ^ 4 + 6 * A ^ 3 * d - 21 * A ^ 2 * d ^ 2 - 20 * A * d ^ 3 - 18 * d ^ 4)) * h31
  unfold P Q at hl
  linear_combination (-5 * A ^ 2 - 11 * A * d - 12 * d ^ 2) ^ 2 * hf -
    (28 * ((-5 * A ^ 2 - 11 * A * d - 12 * d ^ 2) * t - (-5 * A ^ 4 + 14 * A ^ 3 * d - A ^ 2 * d ^ 2 - 4 * A * d ^ 3 + 12 * d ^ 4)) +
      (4*A^2 + 18*A*d + 25*d^2) * (-5 * A ^ 2 - 11 * A * d - 12 * d ^ 2)) * hl -
    (37 * A ^ 8 - 46 * A ^ 7 * d + 426 * A ^ 6 * d ^ 2 + 446 * A ^ 5 * d ^ 3 + 272 * A ^ 4 * d ^ 4 + 641 * A ^ 3 * d ^ 5 + 197 * A ^ 2 * d ^ 6 + 152 * A * d ^ 7 + 279 * d ^ 8) * h31

set_option maxHeartbeats 3000000 in
/-- A degree-ten homogeneous Bézout identity and the two remaining axis equations. -/
theorem only_zero (A d t : K)
    (hc : 7*A^3 + 12*A^2*d + 7*A*d^2 + 22*d^3 = 0)
    (hf : 22*A^4 + 18*A^3*d + 6*A^2*d^2 + 4*A^2*t + 6*A*d^3 +
      18*A*d*t + 7*d^4 + 25*d^2*t + 28*t^2 = 0)
    (hg : 23*A^4 + 7*A^3*d + 28*A^2*d^2 + 27*A*d^3 + 9*A*d*t +
      25*d^4 + 9*d^2*t + 22*t^2 = 0) :
    A = 0 ∧ d = 0 ∧ t = 0 := by
  have h31 : (31 : K) = 0 := by simpa using CharP.cast_eq_zero K 31
  have he := octic A d t hf hg
  have ha : A = 0 := by
    by_contra hn
    apply pow_ne_zero 10 hn
    linear_combination
      (-4 * A ^ 6 * d - A ^ 5 * d ^ 2 - 2 * A ^ 4 * d ^ 3 - 8 * A ^ 3 * d ^ 4 - 15 * A ^ 2 * d ^ 5 + 3 * A * d ^ 6 - 10 * d ^ 7) * hc +
      (-10 * A ^ 2 + 4 * A * d + 10 * d ^ 2) * he -
      (-A ^ 10 + 4 * A ^ 9 * d - A ^ 8 * d ^ 2 - 4 * A ^ 7 * d ^ 3 - 11 * A ^ 6 * d ^ 4 - 5 * A ^ 5 * d ^ 5 - 5 * A ^ 4 * d ^ 6 - 17 * A ^ 3 * d ^ 7 - 13 * A ^ 2 * d ^ 8 - 10 * d ^ 10) * h31
  rw [ha] at hc
  have hd : d = 0 := by
    by_contra hn
    apply pow_ne_zero 3 hn
    linear_combination 24 * hc - 17 * d ^ 3 * h31
  rw [ha, hd] at hf
  refine ⟨ha, hd, ?_⟩
  by_contra hn
  apply pow_ne_zero 2 hn
  linear_combination 10 * hf - 9 * t ^ 2 * h31

#print axioms octic
#print axioms only_zero

end MF25.ReflectionFreeTenthG
