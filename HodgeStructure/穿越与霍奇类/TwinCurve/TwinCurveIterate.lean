import TwinCurveShift

namespace TwinCurve

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem factor_minus {H : Module.End K V} {y : K} {p : V}
    (he : (H^2) p = (y^2) • p) :
    shift H y (shift H y p) = (-2*y) • (shift H y p) := by
  rw [pow_two,mul_apply_eq_comp] at he
  rw [shift_eq,shift_eq,map_sub,map_smul,he]
  module

theorem power_minus {H : Module.End K V} {y : K} {p : V}
    (he : (H^2) p = (y^2) • p) (n : ℕ) :
    (shift H y ^ (n+1)) p = ((-2*y)^n) • (shift H y p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' _ (n+1),mul_apply_eq_comp,ih,map_smul,factor_minus he,pow_succ]
    simp only [mul_smul]

theorem single_minus [CharZero K] {H : Module.End K V} {y : K} {p : V}
    (he : (H^2) p = (y^2) • p) (hy : y ≠ 0) {n : ℕ}
    (hn : (shift H y ^ (n+1)) p = 0) : shift H y p = 0 := by
  rw [power_minus he] at hn
  exact (smul_eq_zero.mp hn).resolve_left (pow_ne_zero n
    (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hy))

end TwinCurve
