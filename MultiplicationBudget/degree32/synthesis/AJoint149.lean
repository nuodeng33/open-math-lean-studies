import Mathlib.Tactic

namespace MF25.AJoint149

theorem target_sign (Y r h s f : ℝ) (hY : Y ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    0 < -h*f/(r*Y^6*s) ↔ 0 < -h*f*r*s := by
  have he : -h*f/(r*Y^6*s) = (-h*f*r*s)/(r^2*Y^6*s^2) := by
    field_simp
  rw [he, lt_div_iff₀ (by positivity : 0 < r^2*Y^6*s^2), zero_mul]

/-- The ratio of the two sign expressions is a positive factor on the chart.
No division by f or j is required. -/
theorem source_sign (t Y r h s f j : ℝ)
    (ht : t ≠ 0) (hY : Y ≠ 0) (hr : r ≠ 0) (hh : h ≠ 0) (hs : s ≠ 0)
    (hp : 0 < t*h/r) :
    let D := -2*h^6*Y^9*t^23/r^7
    let M := t^(-98 : ℤ)*Y^(-39 : ℤ)*(r/h)^26
    let u := t^3*Y*h*s/r
    0 < (-12*f*j/t)/(M*D*u) ↔ 0 < f*j*r*Y*s := by
  intro D M u
  let C := 6*(t*h/r)*h^18*t^70*Y^28/(r^18*s^2)
  have hc : 0 < C := by
    unfold C
    positivity
  have he : (-12*f*j/t)/(M*D*u) = C*(f*j*r*Y*s) := by
    unfold M D u C
    rw [zpow_neg, zpow_neg, show t^(98 : ℤ) = t^(98 : ℕ) by exact zpow_natCast t 98,
      show Y^(39 : ℤ) = Y^(39 : ℕ) by exact zpow_natCast Y 39]
    field_simp
    ring
  rw [he, mul_pos_iff_of_pos_left hc]

theorem count_149 : (924 - 775 : ℤ) = 149 := by decide

theorem count_1788 : (149 * 12 : ℤ) = 1788 := by decide

#print axioms target_sign
#print axioms source_sign
#print axioms count_149
#print axioms count_1788

end MF25.AJoint149
