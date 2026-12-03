import Mathlib.Tactic
namespace MF25.QuarticCrossingTangent
variable {K : Type*} [Field K] [CharZero K]

/-- The five equations of the projected first-order incidence system.
The unknown coefficient of the target column is one. -/
theorem inconsistent (P Q U V q a y z : K) (hu : U ≠ 0) (hv : V ≠ 0)
    (h₁₁ : (8/9)*U*V*q=0)
    (h₉ : V/144+(5/3)*V*q+z=0)
    (h₇ : (P*V+Q*U)/72-U*V/216+
      ((10/3)*(P*V+Q*U)+(2/3)*U*V)*q+
      (2*Q+V/3)*y+(2*P+U/3)*z=0)
    (h₆ : -11*U/2592-5*U*q/6-U*a+y=0)
    (h₅ : -11*V/2592-5*V*q/6-V*a+z=0) : False := by
  have hq : q=0 := by
    rcases mul_eq_zero.mp h₁₁ with h | h
    · exact False.elim ((mul_ne_zero (mul_ne_zero (by norm_num) hu) hv) h)
    · exact h
  rw [hq] at h₉ h₇ h₆ h₅
  have hz : z = -V/144 := by linear_combination h₉
  have hVa : V*(a+29/2592)=0 := by linear_combination -h₅+hz
  have ha : a+29/2592=0 := (mul_eq_zero.mp hVa).resolve_left hv
  have hy : y = -U/144 := by linear_combination h₆+U*ha
  have bad : U*V=0 := by
    linear_combination (-108)*h₇+108*(2*Q+V/3)*hy+108*(2*P+U/3)*hz
  exact (mul_ne_zero hu hv) bad

#print axioms inconsistent

end MF25.QuarticCrossingTangent
