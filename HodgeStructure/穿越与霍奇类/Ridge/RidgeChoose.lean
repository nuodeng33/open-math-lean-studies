import RidgeSample
import Mathlib.RingTheory.Binomial

namespace Ridge
open Polynomial
noncomputable section

def choosePoly (n : ℕ) : ℚ[X] := C ((n.factorial : ℚ)⁻¹) * descPochhammer ℚ n

theorem choose_value (n : ℕ) (z : ℤ) :
    (choosePoly n).eval (z : ℚ) = ((Ring.choose z n : ℤ) : ℚ) := by
  rw [choosePoly,eval_mul,eval_C,←descPochhammer_eval_cast,
      Polynomial.eval_eq_smeval,Ring.descPochhammer_eq_factorial_smul_choose,
      nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
  rw [←mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),one_mul]

theorem choose_top (n : ℕ) : (n.factorial:ℚ) * (choosePoly n).coeff n = 1 := by
  have h := (monic_descPochhammer ℚ n).coeff_natDegree
  rw [descPochhammer_natDegree] at h
  rw [choosePoly,coeff_C_mul,h,mul_one,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero n))]

theorem choose_degree (n : ℕ) : (choosePoly n).natDegree ≤ n := by
  rw [choosePoly]
  apply le_trans natDegree_mul_le
  simp [descPochhammer_natDegree]

end
end Ridge
