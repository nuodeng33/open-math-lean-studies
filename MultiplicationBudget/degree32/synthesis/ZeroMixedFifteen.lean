import Mathlib.Tactic

namespace MF25.ZeroMixedFifteen
variable {F : Type*} [Field F] [CharP F 2]

omit [CharP F 2] in
theorem small_difference (a q u : F) (ha : a≠0)
    (r₁ : a^5*u+a^4*u+a*q+a+q=0) (r₂ : a^4*u+a+q=0) : False := by
  have sq : a^2=0 := by linear_combination (a+1)*r₂-r₁
  exact pow_ne_zero 2 ha sq

theorem collapsed_octic (a z : F) (h : z=a) : a^2+z^2=0 := by
  rw [h]
  linear_combination a^2*(CharP.cast_eq_zero F 2)

theorem local_mass : Odd (1*15:ℕ) := by decide

end MF25.ZeroMixedFifteen
#print axioms MF25.ZeroMixedFifteen.small_difference
#print axioms MF25.ZeroMixedFifteen.collapsed_octic
#print axioms MF25.ZeroMixedFifteen.local_mass
