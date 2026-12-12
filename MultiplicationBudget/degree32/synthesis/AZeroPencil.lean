import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MF25.AZeroPencil

theorem incompatible {r C b : ℝ} (hr : r ≠ 0) (hb : C*b = -r)
    (hc : r*(C+7) = 0) (he : C*r - 2*C*b + 2*r = 0) : False := by
  apply hr
  linear_combination (hc - he - 2*hb)/3

theorem pencil_nonzero {r u w l K : ℝ}
    (hu : u^2*r = -w^3) (hw : w ≠ 0) (hl : l*r = -2*u*w)
    (hk : K*w^2 = 6*u*l^2) :
    -K*w*r^2/2 - 2*u^2*l*r - 4*w^3*l ≠ 0 := by
  have hn : u ≠ 0 := by
    intro h
    apply pow_ne_zero 3 hw
    simpa [h] using hu.symm
  have he : -K*w*r^2/2 - 2*u^2*l*r - 4*w^3*l = -16*u^3*w := by
    apply mul_left_cancel₀ hw
    linear_combination -r^2*hk/2 - 4*l*w*hu + (8*u^2*w - 3*u*l*r)*hl
  rw [he]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hn)) hw

theorem orientation {t u d N M J E : ℝ}
    (ht : t ≠ 0) (hu : u ≠ 0) (hd : d ≠ 0) (hm : M ≠ 0)
    (hj : J = -(t*d)*(N/(12*t*u*d^2))*(M/(108*t*d^3)))
    (he : E = -M/(216*t*d^3*u)) :
    (0 < J*E ↔ 0 < d*N) ∧ (0 < J ↔ 0 < -t*u*N*M) := by
  have hp : J*E = (d*N)*(M/(t*u*d^4))^2/279936 := by
    rw [hj, he]
    field_simp
    ring
  have hq : J = (-t*u*N*M)/(1296*(t*u*d^2)^2) := by
    rw [hj]
    field_simp
    ring
  have h₁ := sq_pos_of_ne_zero (div_ne_zero hm
    (mul_ne_zero (mul_ne_zero ht hu) (pow_ne_zero 4 hd)))
  have h₂ := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero ht hu) (pow_ne_zero 2 hd))
  constructor
  · rw [hp, div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 279936),
      mul_pos_iff_of_pos_right h₁]
  · rw [hq, div_pos_iff_of_pos_right (mul_pos (by norm_num) h₂)]

#print axioms incompatible
#print axioms pencil_nonzero
#print axioms orientation

end MF25.AZeroPencil
