import Mathlib.Tactic

namespace MF25.ALinearSmall

variable {K : Type*} [Field K] [CharZero K]

theorem vanishing (l s a : K)
    (h₁ : 2*l^2 - 15*l*s + 9*s^2/2 - 4*a = 0)
    (h₂ : 24*l^2 + 12*l*s - 5*s^2 - 16*a = 0)
    (h₃ : 88*l^2 - 28*l*s - s^2 - 68*a = 0) :
    l = 0 ∧ s = 0 ∧ a = 0 := by
  have hq : 16*l^2 + 72*l*s - 23*s^2 = 0 := by
    linear_combination h₂ - 4*h₁
  have hp : s*(128*l - s) = 0 := by
    linear_combination 27*hq - 8*(h₃ - 17*h₁)
  have hs : s = 0 := by
    by_contra hn
    have hl := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hn)
    rw [← hl] at hq
    have hl0 : l = 0 := by
      by_contra hne
      apply pow_ne_zero 2 hne
      linear_combination -hq / 367600
    exact hn (by rw [← hl, hl0, mul_zero])
  rw [hs] at hq
  have hl : l = 0 := by
    by_contra hn
    apply pow_ne_zero 2 hn
    linear_combination hq / 16
  rw [hl, hs] at h₁
  exact ⟨hl, hs, by linear_combination -h₁ / 4⟩

theorem exclusion (l g r : K) (hr : r = 3) (hg : 2*g = 0)
    (he : 2*l*g*r + r^3/4 - 3*r^2/2 + 2*r + 2 = 0) : False := by
  have hg0 := (mul_eq_zero.mp hg).resolve_left two_ne_zero
  rw [hr, hg0] at he
  norm_num at he

#print axioms vanishing
#print axioms exclusion

end MF25.ALinearSmall
