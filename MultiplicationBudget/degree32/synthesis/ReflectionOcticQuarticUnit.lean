import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.ReflectionOcticQuarticUnit

variable {K : Type*} [Field K] [CharZero K]

/-- The nontrivial branch forces the repeated root 6*q + 1 = 0. -/
theorem quartic_split {q a H T : K} (hq : q ≠ 0)
    (h₁ : (H+T)*q + 64*a + q^2*(H+2*T) - 32*a/3 = 0)
    (h₂ : H/3 + 2*q*(H+T) = 0)
    (hd : H = 0 ∨ q^2*(H+2*T) = 32*a/3) :
    (a = 0 ∧ H = 0 ∧ T = 0) ∨ (6*q+1 = 0 ∧ H = 384*a ∧ T = 0) := by
  rcases hd with hh | he
  · left
    have ht : T = 0 := by
      apply mul_left_cancel₀ hq
      linear_combination h₂/2 - (q + 1/6)*hh
    refine ⟨?_, hh, ht⟩
    rw [hh, ht] at h₁
    linear_combination 3*h₁/160
  · have hs : q*(H+T) = -64*a := by linear_combination h₁ - he
    have hh : H = 384*a := by linear_combination 3*h₂ - 6*hs
    have hp : a*(6*q+1)^2 = 0 := by
      linear_combination 3*(2*q*hs - q^2*hh - he)/32
    rcases mul_eq_zero.mp hp with ha | hr
    · left
      have hz : H = 0 := by rw [hh, ha, mul_zero]
      refine ⟨ha, hz, ?_⟩
      apply mul_left_cancel₀ hq
      linear_combination hs - q*hz - 64*ha
    · have hn : 6*q+1 = 0 := Classical.byContradiction fun h => pow_ne_zero 2 h hr
      refine Or.inr ⟨hn, hh, ?_⟩
      apply mul_left_cancel₀ hq
      linear_combination hs - q*hh - 64*a*hn

/-- The two remaining rows force a = 0 independently of q, H and T. -/
theorem exclude_nonzero {a u : K} (ha : a ≠ 0)
    (hu : -40 + (u+2)*24 = 0)
    (he : 600*a - 120*a*u + 48*a*(3*u-34) + 2*576*a + (-u+5/3)*(264*a) = 0) :
    False := by
  have hu' : u = -1/3 := by linear_combination hu/24
  rw [hu'] at he
  apply ha
  linear_combination he/640

#print axioms quartic_split
#print axioms exclude_nonzero

end MF25.ReflectionOcticQuarticUnit
