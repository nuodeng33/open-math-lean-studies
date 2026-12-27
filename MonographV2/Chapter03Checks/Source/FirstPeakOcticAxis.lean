import FirstPeakOcticSmallEnd

/-! The shared chart with vanishing odd fifth direction. Only the fourth through ninth projected rows enter. No division by a projective coordinate is used. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

theorem zero_axis {t c r a b s : K} (hb : b≠0) (h : a≠0 ∨ s≠0)
    (r4 : -160*a*b+2*r*s=0)
    (r5 : (-32+40*t)*a+(4+2*c)*s=0)
    (r6 : (-32+40*t)*b+(4+2*c)*r=0)
    (r7 : (-256*b-160*t*b+32*r-4*c*r)*a+(32*b-4*c*b-4*r)*s=0)
    (r8 : (12+56*t+36*t^2-8*t^3+40*c)*a+(-1-6*t-3*t^2-4*c)*s=0)
    (r9 : (12+56*t+36*t^2-8*t^3+40*c)*b+(-1-6*t-3*t^2-4*c)*r=0) : False := by
  have v : b*s=a*r := by
    by_contra ns
    have e : 4+2*c=0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr ns)
      linear_combination b*r5-a*r6
    have k : -1-6*t-3*t^2-4*c=0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr ns)
      linear_combination b*r8-a*r9
    have u : t=4/5 := by
      apply mul_left_cancel₀ hb
      linear_combination (r6-r*e)/40
    have j : c= -2 := by linear_combination e/2
    rw [u,j] at k
    norm_num at k
  have na : a≠0 := by
    intro z
    rw [z,zero_mul] at v
    exact (h.resolve_left (not_not.mpr z)) ((mul_eq_zero.mp v).resolve_left hb)
  have m : r^2=80*b^2 := by
    apply mul_left_cancel₀ na
    linear_combination b*r4/2-r*v
  have d : -384*b^2+80*b*r-4*r^2=0 := by
    apply mul_left_cancel₀ na
    linear_combination b*r7+4*a*b*r6-(32*b-4*c*b-4*r)*v
  have z : r=44*b/5 := by
    apply mul_left_cancel₀ hb
    linear_combination (d+4*m)/80
  rw [z] at m
  apply pow_ne_zero 2 hb
  linear_combination -25*m/64

omit [CharZero K] in
theorem displacement_only {s t c : K} (nz : s≠0) (low : (4+2*c)*s=0)
    (high : (-1-6*t-3*t^2-4*c)*s=0) : (3*t+3)^2=30 := by
  have k := (mul_eq_zero.mp low).resolve_right nz
  have h := (mul_eq_zero.mp high).resolve_right nz
  linear_combination -3*h-6*k

#print axioms zero_axis
#print axioms displacement_only
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
