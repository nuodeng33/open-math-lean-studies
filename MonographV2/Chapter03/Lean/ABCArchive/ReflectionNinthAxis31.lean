module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace MF25.ReflectionNinthAxis31

/-- In characteristic 31 all nine coordinates vanish. The integer
combinations implement the modular inverses directly in any such field. -/
theorem axis_zero {K : Type*} [Field K] [CharP K 31] {d u x s t c f h v : K}
    (e₁ : 22*h*d + 11*v = 0)
    (e₂ : 2*d^2 + u = 0)
    (e₃ : 22*d^3 + 12*f^2 + 30*x = 0)
    (e₄ : 28*d^2 + 3*u = 0)
    (e₅ : 3*d^3 + 9*f^2 + 2*s = 0)
    (e₆ : h + 23*d^4 + 29*d^2*t + 9*d*f^2 + 30*t^2 = 0)
    (e₇ : 4*d^3 + 10*f^2 + 2*c = 0)
    (e₈ : 29*d^2 + 29*t = 0)
    (e₉ : 15*d^3 + 25*d*t + 23*f^2 + 9*c = 0) :
    d = 0 ∧ u = 0 ∧ x = 0 ∧ s = 0 ∧ t = 0 ∧ c = 0 ∧ f = 0 ∧ h = 0 ∧ v = 0 := by
  have hp : (31 : K) = 0 := by simpa using CharP.cast_eq_zero K 31
  have hd2 : d^2 = 0 := by
    linear_combination 24*(e₄ - 3*e₂) - 17*d^2*hp
  have hd : d = 0 := Classical.byContradiction fun hn => pow_ne_zero 2 hn hd2
  subst d
  simp only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 4 ≠ 0), mul_zero, zero_mul, add_zero, zero_add] at e₁ e₂ e₃ e₅ e₆ e₇ e₈ e₉
  have ht : t = 0 := by linear_combination 15*e₈ - 14*t*hp
  have hh : h = 0 := by linear_combination e₆ - 30*t*ht
  have hv : v = 0 := by linear_combination 17*e₁ - 6*v*hp
  have hf2 : f^2 = 0 := by
    linear_combination 12*(9*e₇ - 2*e₉) - 17*f^2*hp
  have hf : f = 0 := Classical.byContradiction fun hn => pow_ne_zero 2 hn hf2
  refine ⟨rfl, e₂, ?_, ?_, ht, ?_, hf, hh, hv⟩
  · linear_combination x*hp - e₃ + 12*hf2
  · linear_combination 16*(e₅ - 9*hf2) - s*hp
  · linear_combination 16*(e₇ - 10*hf2) - c*hp


end MF25.ReflectionNinthAxis31
