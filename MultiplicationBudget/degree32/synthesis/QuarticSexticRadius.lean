import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MF25.QuarticSexticRadius
variable {K : Type*} [Field K] [CharZero K]

/-- The two highest surviving coefficients of the split-divisor branch. -/
theorem split_shape (g h : K) (h5 : g*(5*g^2-6*h)=0)
    (h4 : 5*g^4-2*g^2*h-2*h^2=0) : g=0 ∧ h=0 := by
  have G : g=0 := by
    rcases mul_eq_zero.mp h5 with hg|hs
    · exact hg
    · have hpow : g^4=0 := by
        linear_combination (18*h4-(11*g^2+6*h)*hs)/35
      exact (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp hpow
  subst g
  have H : h^2=0 := by linear_combination -h4/2
  exact ⟨rfl,(pow_eq_zero_iff (by decide : 2 ≠ 0)).mp H⟩

/-- The incompatible angular odd equations in the presence of a sextic head. -/
theorem angular_sextic (p v : K) (hv : v ≠ 0) (h3 : v^2=8*p^3)
    (h5 : p*(2*p^3-3*v^2)=0) : False := by
  have P : p ≠ 0 := by
    intro H
    subst p
    have V : v^2=0 := by linear_combination h3
    exact hv ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp V)
  have h' := (mul_eq_zero.mp h5).resolve_left P
  have V : v^2=0 := by linear_combination (-4*h'-h3)/11
  exact hv ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp V)

#print axioms split_shape
#print axioms angular_sextic
end MF25.QuarticSexticRadius
