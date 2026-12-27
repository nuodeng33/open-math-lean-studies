import FirstPeakOcticSmallEnd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ByContra

/-! For each auxiliary column, two minors suffice on the compensated constant-pole face. The proof never selects a nonzero entry of the first row. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

namespace Vertical
variable {a b f e x d : K}

omit [CharZero K] in
theorem combine (h : a*f+b*e=0) (nz : f≠0 ∨ e≠0)
    {l m u v : K} (r : f*(l*x+m*d)+e*(u*x+v*d)=0) :
    (a*u-b*l)*x+(a*v-b*m)*d=0 := by
  rcases nz with hf|he
  · apply mul_left_cancel₀ hf
    linear_combination (u*x+v*d)*h-b*r
  apply mul_left_cancel₀ he
  linear_combination a*r-(l*x+m*d)*h

omit [CharZero K] in
theorem minor {w z : K} (h : a*x+b*d=0) (k : w*x+z*d=0) (nz : x≠0 ∨ d≠0) :
    a*z-w*b=0 := by
  rcases nz with h0|h0
  · apply mul_left_cancel₀ h0
    linear_combination z*h-b*k
  apply mul_left_cancel₀ h0
  linear_combination a*k-w*h

theorem independent {k l m n y t : K}
    (r : a*x+b*d=0) (s : k*x+l*d=0) (u : m*x+n*d=0)
    (nz : x≠0 ∨ d≠0) (h : y*(a*l-k*b)+t*(a*n-m*b)=1) : False := by
  rw [minor r s nz,minor r u nz,mul_zero,mul_zero,zero_add] at h
  exact zero_ne_one h

#print axioms combine
#print axioms minor
#print axioms independent
end Vertical
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
