import FirstPeakOcticVertical

/-! The only finite center at a pole of the last displacement. The pole of the half-difference is excluded with both auxiliary coefficients allowed to vanish. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

namespace Vertical
variable {a b f n t x u P Q η : K}

omit [CharZero K] in
theorem zero_b (p : P*Q=0) (e : P=Q) : P=0 ∧ Q=0 := by
  rw [e] at p
  have k := (mul_eq_zero.mp p).elim id id
  exact ⟨e.trans k,k⟩

theorem center (ht : 20*b=t+1)
    (hu : -8*b*x^3-40*b*x^2-60*b*x-40*b+u+5*x^2/3+5*x+2=0)
    (ha : 40*a-2*f*t-2*f+60*b^2*P-P/3+Q=0)
    (h4 : x*H a b n=0)
    (h0 : -H a b n*(x^2+6*x+6)/6+2*f/3-(x+2)*T b P Q=0)
    (h7 : 2*x*H a b n/3+H a b n-2*f/3+2*T b P Q=0)
    (h10 : 80*a*b*x*t-120*a*b*x+240*a*b*t-600*a*b-6*a*t+34*a
      -6*b*f*t+34*b*f-2*f+2*x*t*n/3-x*n+2*t*n-5*n/3+
      (40*b^3*t-380*b^3+40*b^2-b)*P+(2*b*t-9*b+2/3)*Q=0)
    (sep : P*Q=0) (active : a≠0 ∨ f≠0 ∨ n≠0 ∨ P≠0 ∨ Q≠0) :
    x=0 ∧ u=2*t := by
  have x0 : x=0 := by
    by_contra hx
    have z := (mul_eq_zero.mp h4).resolve_left hx
    have tz : T b P Q=0 := by
      apply mul_left_cancel₀ hx
      linear_combination -h0-h7-(x^2+2*x)*z/6
    have f0 : f=0 := by
      rw [tz,z] at h7
      linear_combination -3*h7/2
    rw [f0] at ha h10
    obtain ⟨p,q⟩ : P=0 ∧ Q=0 := by
      by_cases v : b=0
      · have k : n=0 := by simpa [H,v] using z
        have j : t= -1 := by linear_combination 20*v-ht
        rw [v,k,j] at h10
        rw [v,j] at ha
        exact zero_b sep (by linear_combination 3*h10-3*ha)
      exact columns v sep tz
    rw [p,q] at ha
    have a0 : a=0 := by linear_combination ha/40
    have n0 : n=0 := by simpa [H,a0] using z
    simp [p,q,a0,f0,n0] at active
  rw [x0] at hu
  exact ⟨x0,by linear_combination hu+2*ht⟩

theorem infinite (h1 : -8*a+u*f=0)
    (h4 : η=0) (hi : H a b n=0 ∧ η= -6*T b P Q)
    (h7 : -2*f/3+2*T b P Q=0)
    (h8 : 40*a-2*f*(t+1)+60*b^2*P-P/3+Q=0)
    (sep : P*Q=0) (active : a≠0 ∨ f≠0 ∨ n≠0 ∨ P≠0 ∨ Q≠0) : False := by
  have tz : T b P Q=0 := by linear_combination (hi.2-h4)/6
  have f0 : f=0 := by linear_combination 3*tz-3*h7/2
  rw [f0] at h1 h8
  have a0 : a=0 := by linear_combination -h1/8
  have n0 : n=0 := by simpa [H,a0] using hi.1
  obtain ⟨p,q⟩ : P=0 ∧ Q=0 := by
    by_cases v : b=0
    · rw [v,a0] at h8
      rcases mul_eq_zero.mp sep with hp|hq
      · rw [hp] at h8
        exact ⟨hp,by linear_combination h8⟩
      rw [hq] at h8
      exact ⟨by linear_combination -3*h8,hq⟩
    exact columns v sep tz
  simp [p,q,a0,f0,n0] at active

#print axioms center
#print axioms infinite
end Vertical
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
