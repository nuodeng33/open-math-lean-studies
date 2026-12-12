import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MF25.AQuadratic113

/-- After cancellation the parameter s occurs only through its 120th power. -/
theorem orientation {s k U v J D M u : ℝ}
    (hs : s ≠ 0) (hu : U ≠ 0) (hk : 0 < k)
    (hd : D = -k^5/s^37) (hm : M = s^163/k^26) (he : u = k*U/s^7) :
    0 < (-13*v*J/s)/(D*M*u) ↔ 0 < v*J*U := by
  have hp : 0 < s^120 := by
    rw [show 120 = 60*2 by decide, pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero 60 hs)
  have hf : 0 < 13*k^20/(U^2*s^120) :=
    div_pos (mul_pos (by norm_num) (pow_pos hk 20)) (mul_pos (sq_pos_of_ne_zero hu) hp)
  have h : (-13*v*J/s)/(D*M*u) = (v*J*U)*(13*k^20/(U^2*s^120)) := by
    rw [hd, hm, he]
    field_simp
  rw [h, mul_pos_iff_of_pos_right hf]

theorem counts : (588 : ℕ) - 475 = 113 ∧ (113 : ℕ)*13 = 1469 ∧
    (18838 : ℕ) + 2*1469 = 21776 := by norm_num

#print axioms orientation
#print axioms counts

end MF25.AQuadratic113
