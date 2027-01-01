import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace ReachCurve

theorem lower (e d m : ℤ)
    (trace : ((3*e-2)-1)*d ≤ ((3*e-2)+2)*m) : (e-1)*d ≤ e*m := by
  linarith

theorem residual (e d m : ℤ) (he : 4 ≤ e)
    (trace : ((3*e-2)-1)*d ≤ ((3*e-2)+2)*m) (ub : m≤d-1) :
    e ≤ d ∧ e-1 ≤ m ∧ (m=e-1 ↔ d=e) := by
  have b := lower e d m trace
  have de : e≤d := by
    have := mul_le_mul_of_nonneg_left ub (show 0 ≤ e by omega)
    linarith
  have me : e-1 ≤ m := by
    have := mul_le_mul_of_nonneg_left de (show 0 ≤ e-1 by omega)
    apply le_of_mul_le_mul_left _ (show 0 < e by omega)
    linarith
  refine ⟨de,me,?_,fun h => by omega⟩
  intro h
  apply le_antisymm _ de
  apply le_of_mul_le_mul_left _ (show 0 < e-1 by omega)
  rw [h] at b
  linarith

theorem profile (e d k r s u : ℕ)
    (degrees : 3*d=3*e+3*u+3*k)
    (ram : 2*d=2+(3*d-(3*e+u))+r)
    (distinct : s ≤ r) (anchor : 2*e+1 ≤ s+3) :
    k=0 ∧ u+e=d ∧ r+2=2*e ∧ s=r ∧ e≤d := by
  omega

end ReachCurve
