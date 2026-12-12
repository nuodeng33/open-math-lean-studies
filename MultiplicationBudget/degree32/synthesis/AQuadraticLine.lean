import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.AQuadraticLine

variable {K : Type*} [Field K] [CharZero K]

theorem no_common_root {x : K}
    (hp : 42*x^4 - 74*x^3 + 42*x^2 - 6*x - 1 = 0)
    (hq : 36*x^4 - 60*x^3 + 20*x^2 + 6*x - 3 = 0) : False := by
  have h : (29075 : K) = 0 := by
    linear_combination (2061504*x^3 - 2384712*x^2 - 100404*x + 318406)*hp
      + (-2405088*x^3 + 3011220*x^2 - 834998*x - 115827)*hq
  exact (by norm_num : (29075 : K) ≠ 0) h

theorem line_constraint {l u g : K}
    (he : (2*l+u-1)*(-2*l^2+4*l+u-1) + 2*u*g = 0)
    (hz : u = 0 → g^2 = 0 ∧ l = 1/2)
    (hn : u ≠ 0 → 2*l+u-1 ≠ 0 → u^19*(u+1)^50 = 0 ∧ (u = -1 → (l-1)^7 = 0)) :
    g = 0 ∧ u = 1-2*l := by
  by_cases hu : u = 0
  · obtain ⟨hg, hl⟩ := hz hu
    exact ⟨Classical.byContradiction fun h => pow_ne_zero 2 h hg,
      by linear_combination hu + 2*hl⟩
  have hs : 2*l+u-1 = 0 := by
    by_contra h
    obtain ⟨hp, hl⟩ := hn hu h
    have hp' := (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 19 hu)
    have hu' : u+1 = 0 := Classical.byContradiction fun h => pow_ne_zero 50 h hp'
    have hl' := hl (by linear_combination hu')
    have hl0 : l-1 = 0 := Classical.byContradiction fun h => pow_ne_zero 7 h hl'
    apply h
    linear_combination 2*hl0 + hu'
  rw [hs, zero_mul, zero_add] at he
  exact ⟨(mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hu),
    by linear_combination hs⟩

/-- The determinant on the line is 2*(l-1)^3. -/
theorem recover {u l g w r q s : K} (hu : u = 1-2*l) (hg : g = 0) (hl : l ≠ 1)
    (e₁ : 2*u*w + l*r + (3*l^2 - 5*l + 3/2)*q + (l-1/2)*s = 0)
    (e₂ : (2*g - 2*l^2 + 6*l + 2*u - 2)*w + (-l-u)*r +
      (l^3 - 21*l^2/2 - 6*l*u + 25*l/2 - 3*u^2/4 + 5*u - 13/4)*q +
      (3*l^2/2 - 7*l/2 - u^2/4 - u + 5/4)*s = 0) :
    w = (2*l-3)*q/4 + s/4 ∧ r = (1-l)*q := by
  subst u g
  have hd : 2*(l-1)^3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 (sub_ne_zero.mpr hl))
  constructor
  · apply mul_left_cancel₀ hd
    linear_combination (l-1)*e₁ - l*e₂
  · apply mul_left_cancel₀ hd
    linear_combination 2*l*(l-1)*e₁ + (2-4*l)*e₂

#print axioms no_common_root
#print axioms line_constraint
#print axioms recover

end MF25.AQuadraticLine
