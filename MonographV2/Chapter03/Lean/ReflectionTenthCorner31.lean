import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.ReflectionTenthCorner31

variable {K : Type*} [Field K] [CharP K 31]

theorem first_corner (hns : ∀ z : K, z ^ 2 ≠ 3) (a d w : K)
    (hq : 12*a^2 + 14*a*d + 15*a*w + 4*d^2 + 5*d*w = 0)
    (hl : 24*a + 27*d + 13*w = 0) : a = 0 ∧ d = 0 ∧ w = 0 := by
  have h31 : (31 : K) = 0 := by simpa using CharP.cast_eq_zero K 31
  have h : a^2 + 7*a*d + 27*d^2 = 0 := by
    linear_combination
      12 * (13 * hq - (15*a + 5*d) * hl + (7*a^2 + 14*a*d + 14*d^2) * h31) -
      5 * (a^2 + 7*a*d + 27*d^2) * h31
  have hd : d = 0 := by
    by_contra hn
    apply hns ((2*a + 7*d) / d)
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hn)]
    linear_combination 4 * h - 2*d^2 * h31
  rw [hd] at h
  have ha : a = 0 := by
    by_contra hn
    exact pow_ne_zero 2 hn (by simpa using h)
  rw [hd, ha] at hl
  exact ⟨ha, hd, by linear_combination 12 * hl - 5*w * h31⟩

private theorem axis (f g r : K) (hfg : f*g = -1)
    (hs : 12*f - 8 = 0) (hr : 12*g - r - 8 = 0) :
    f = 11 ∧ g = 14 ∧ r = 5 := by
  have h31 : (31 : K) = 0 := by simpa using CharP.cast_eq_zero K 31
  have hf : f = 11 := by linear_combination 13 * hs - (5*f - 3) * h31
  rw [hf] at hfg
  have hg : g = 14 := by linear_combination 17 * hfg - (6*g + 1) * h31
  rw [hg] at hr
  exact ⟨hf, hg, by linear_combination -hr + 5 * h31⟩

theorem second_corner (hns : ∀ z : K, z ^ 2 ≠ 6) (f g u s r : K)
    (hfg : f*g = -1) (hs : f*u + 12*f - s - 8 = 0) (hr : u*g + 12*g - r - 8 = 0)
    (he : 3*f*u + 22*f*g + 2*f + 3*u*g + 2*u + 5*s + 2*g + 5*r + 9 = 0)
    (hz : s*r = 0) :
    u = 0 ∧ ((f = 11 ∧ g = 14 ∧ s = 0 ∧ r = 5) ∨
      (f = 14 ∧ g = 11 ∧ s = 5 ∧ r = 0)) := by
  have h31 : (31 : K) = 0 := by simpa using CharP.cast_eq_zero K 31
  have h : u * ((2*f + 8)^2 - 6) = 0 := by
    have hlin : 8*f*u + 8*u*g + 2*u = 0 := by
      linear_combination he - 22 * hfg + 5 * hs + 5 * hr - (2*f + 2*g - 3) * h31
    have hquad : u * (8*f^2 + 2*f - 8) = 0 := by
      linear_combination f * hlin - 8*u * hfg
    linear_combination 16 * hquad + u * (-4*f^2 + 6) * h31
  have hu := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (hns (2*f + 8)))
  simp only [hu, mul_zero, zero_mul, zero_add] at hs hr
  refine ⟨hu, ?_⟩
  rcases mul_eq_zero.mp hz with hsz | hrz
  · rw [hsz, sub_zero] at hs
    obtain ⟨hf, hg, hr5⟩ := axis f g r hfg hs hr
    exact Or.inl ⟨hf, hg, hsz, hr5⟩
  · rw [hrz, sub_zero] at hr
    obtain ⟨hg, hf, hs5⟩ := axis g f s (by rw [mul_comm, hfg]) hr hs
    exact Or.inr ⟨hf, hg, hs5, hrz⟩

#print axioms first_corner
#print axioms axis
#print axioms second_corner

end MF25.ReflectionTenthCorner31
