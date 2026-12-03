import Mathlib.Tactic

namespace MF25.SuperquarticCritical

/-- With a dominant sextic gap, all odd rows have already paid loss three. -/
theorem sextic_budget (n j c : ℤ) (h : 4*j+2*c+3 ≤ 4*n+3) :
    c ≤ 2*(n-j) := by omega

/-- With a dominant quintic gap, even weak rows cannot acquire extra
amplitude at the top level, and each drop permits at most two powers. -/
theorem quintic_budget (n j c : ℤ) (hj : j ≤ n) (h : 4*j+3*c ≤ 4*n+2) :
    c ≤ 2*(n-j) := by omega

variable {F : Type*} [Field F] [CharZero F]
private def c11 (t : F) := t/12-13/108
private def c9 (u v t : F) := u/6+v/6-t^2/8+5*t/12-1/72
private def c5 (u v t : F) := -u^2/4+u*t/2-7*u/12-v/6+t^2/4-t/12+1/48
private def c3 (u v t : F) := -u*t/6-2*u/9-v/9+t^2/12+5*t/36+1/108

/-- The pure cubic-amplitude limit on the sextic side is inconsistent
even before using the ordinary sextic row. -/
theorem sextic_pure_limit (u v t : F)
    (h11 : c11 t = 0) (h9 : c9 u v t = 0)
    (h5 : c5 u v t = 0) (h3 : c3 u v t = 0) : False := by
  unfold c11 at h11
  have ht : t = 13/9 := by linear_combination 12*h11
  subst t
  unfold c9 at h9
  unfold c5 at h5
  unfold c3 at h3
  have hu : u = 65/38 := by
    linear_combination -(36/38 : F)*(2*h9+3*h3)
  subst u
  have hv : v = -3769/1026 := by linear_combination 6*h9
  subst v
  norm_num at h5

/-- In the pure quintic limit the unchanged strong low row supplies the
last condition; the two primitive univariate polynomials are coprime. -/
theorem quintic_pure_limit (u v t : F)
    (h11 : c11 t = 0) (h6 : c5 u v t = 0) (h3 : c3 u v t = 0)
    (h5 : 84*u^2+48*u*v-44*u-8*v+1+
      t*(36*u^2+108*u+48*v-15)=0) : False := by
  unfold c11 at h11
  have ht : t = 13/9 := by linear_combination 12*h11
  subst t
  unfold c3 at h3
  unfold c5 at h6
  have hv : v=373/108-25*u/6 := by linear_combination -9*h3
  subst v
  have h : (1:F) = 0 := by
    linear_combination (5015520*u/7306159+615276/1043737)*h6 +
      (666873/116898544-156735*u/58449272)*h5
  exact one_ne_zero h

#print axioms sextic_budget
#print axioms quintic_budget
#print axioms sextic_pure_limit
#print axioms quintic_pure_limit
end MF25.SuperquarticCritical
