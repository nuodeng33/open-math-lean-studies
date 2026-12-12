import Mathlib.Tactic.Linarith

namespace MF25.ReflectionTenthSigns

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem first_positive (d : K) : 45*d^2 - 30*d + 47 > 0 := by
  linarith only [sq_nonneg (3*d - 1)]

theorem second_positive (d : K) : 15*d^2 - 3*d + 4 > 0 := by
  linarith only [sq_nonneg (10*d - 1)]

theorem mixed_positive (d x : K) :
    30*d^2 + 30*d*x - 6*d + 10*x^2 - 3*x + 8 > 0 := by
  linarith only [sq_nonneg (d + x/2 - 1/10), sq_nonneg x]

theorem joint_vanishing {p j g w : K}
    (hg : g = -8*w/9) (hm : j-p = -8*g/3) (hs : j+p/2 = 5*w/2)
    (hz : p = 0 ∨ j = 0) : w = 0 ∧ g = 0 ∧ p = 0 ∧ j = 0 := by
  have hp : 81*p = 7*w := by linarith only [hg, hm, hs]
  have hj : 81*j = 199*w := by linarith only [hg, hm, hs]
  have hw : w = 0 := by rcases hz with h | h <;> linarith
  exact ⟨hw, by linarith, by linarith, by linarith⟩

#print axioms first_positive
#print axioms second_positive
#print axioms mixed_positive
#print axioms joint_vanishing

end MF25.ReflectionTenthSigns
