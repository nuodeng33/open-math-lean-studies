import Mathlib.Tactic

namespace MF25.ReflectionMonomial

set_option maxHeartbeats 2000000 in
/-- Reduction modulo M gives linear representatives for z² and z³.
Their compatibility would force a unit modulo M to vanish. -/
theorem exclusion {K : Type*} [Field K] [CharZero K] (f z H : K) (hH : H ≠ 0) :
    let M := 5 * f ^ 2 - 40 * f + 66
    let q := -5400 * z ^ 3 + (360 * f - 5850) * z ^ 2 + 2 * f ^ 3 - 27 * f ^ 2 + 90 * f
    M ^ 2 = 0 →
    (60 * f ^ 2 + 3900 * f - 9000) * z ^ 2 - f ^ 4 + 18 * f ^ 3 - 90 * f ^ 2 + 600 = 0 →
    q * H - 900 * M = 0 → False := by
  intro M q hm2 hn hqH
  have hm : M = 0 := by
    by_contra h
    exact pow_ne_zero 2 h hm2
  rw [hm, mul_zero, sub_zero] at hqH
  have hq := (mul_eq_zero.mp hqH).resolve_right hH
  unfold M at hm
  unfold q at hq
  have hz2 : z ^ 2 = (17375 * f - 98347) / 74475 := by
    linear_combination (-365 * f + 2104) / 500472 * hn -
      ((-365 * f - 24541) / 41706 * z ^ 2 +
        (1825 * f ^ 3 - 28770 * f ^ 2 + 99360 * f + 227844) / 12511800) * hm
  have hz3 : z ^ 3 = (-493477 * f + 2797654) / 2234250 := by
    linear_combination -hq / 5400 + (360 * f - 5850) / 5400 * hz2 +
      (662 * f + 24159) / 8937000 * hm
  have hw : ((-493477 * f + 2797654) / 2234250) ^ 2 =
      ((17375 * f - 98347) / 74475) ^ 3 := by
    rw [← hz2, ← hz3]
    ring
  have hr : (-1253384680017260 * f + 7110855629036453) / 4130774959218750 = 0 := by
    linear_combination hw -
      (-20981398437500 * f + 269034230956599) / 8261549918437500 * hm
  have hunit : (1 : K) = 0 := by
    linear_combination
      (20395478386888003125000 * f - 47453698667256385781250) / 52705950691735397 * hr -
      (-6412135331028445874097542480) / 273052145099574346566761 * hm
  exact one_ne_zero hunit

#print axioms exclusion

end MF25.ReflectionMonomial
