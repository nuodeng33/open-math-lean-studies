import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.ReflectionNinthAxis

variable {F : Type*} [Field F] [CharZero F]

def M (f : F) := 5*f^2 - 40*f + 66
def Q (f : F) := f^2 + 65*f - 150
def P (f : F) := -5*f^3 + 60*f^2 - 198*f + 108
def R (f : F) := 65*f^3 - 1485*f^2 + 16194*f - 16254

/-- The first Bezout certificate excludes the slice d = 0. -/
theorem exclude_zero {f : F} (hm : M f = 0) (hp : P f = 0) : False := by
  unfold M at hm
  unfold P at hp
  have h : (324 : F) = 0 := by
    linear_combination (35*f^2 - 225*f + 144)*hm + (35*f - 85)*hp
  exact (by norm_num : (324 : F) ≠ 0) h

/-- The second Bezout certificate excludes the roots of the residual cubic. -/
theorem exclude_nonzero {f : F} (hq : Q f = 0) (hr : R f = 0) : False := by
  unfold Q at hq
  unfold R at hr
  have h : (182048841972 : F) = 0 := by
    linear_combination (-12905555*f^2 + 266477790*f - 2659390698)*hq
      + (198547*f + 13341932)*hr
  exact (by norm_num : (182048841972 : F) ≠ 0) h

omit [CharZero F] in
/-- Eliminate t and reduce powers of d using 48*d^3 = M f.
Multiplication by four keeps every coefficient integral. -/
theorem eliminate_t {d f t : F} (hm : 48*d^3 = M f)
    (hu : 360*d^3*f - 5400*d^3 + 1080*d*t + P f = 0)
    (hv : -96*d^5 + 120*d^3*t + 6*d^2*f^2 - 300*d^2*f + 186*d^2 - M f*t = 0) :
    3*M f*R f = 0 := by
  unfold M at hm hv ⊢
  unfold P at hu
  unfold R
  linear_combination
    (d^3*(45360 - 3600*f) - 175*f^3 + 4215*f^2 - 47790*f + 48330)*hm
      - 4320*d*hv + 4*(120*d^3 - (5*f^2 - 40*f + 66))*hu

theorem ninth_axis {d f t : F} (hm : 48*d^3 = 5*f^2 - 40*f + 66)
    (hq : d^2*(f^2 + 65*f - 150) = 0)
    (hu : 360*d^3*f - 5400*d^3 + 1080*d*t - 5*f^3 + 60*f^2 - 198*f + 108 = 0)
    (hv : -96*d^5 + 120*d^3*t + 6*d^2*f^2 - 300*d^2*f + 186*d^2
      - 5*f^2*t + 40*f*t - 66*t = 0) : False := by
  have hu' : 360*d^3*f - 5400*d^3 + 1080*d*t + P f = 0 := by
    unfold P
    linear_combination hu
  by_cases hd : d = 0
  · subst d
    exact exclude_zero (f := f) (by simpa [M] using hm.symm) (by simpa using hu')
  · have hv' : -96*d^5 + 120*d^3*t + 6*d^2*f^2 - 300*d^2*f + 186*d^2 - M f*t = 0 := by
      unfold M
      linear_combination hv
    have hm' : M f ≠ 0 := by
      unfold M
      rw [← hm]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hd)
    exact exclude_nonzero (f := f) ((mul_eq_zero.mp hq).resolve_left (pow_ne_zero 2 hd))
      ((mul_eq_zero.mp (eliminate_t hm hu' hv')).resolve_left (mul_ne_zero (by norm_num) hm'))

#print axioms exclude_zero
#print axioms exclude_nonzero
#print axioms eliminate_t
#print axioms ninth_axis

end MF25.ReflectionNinthAxis
