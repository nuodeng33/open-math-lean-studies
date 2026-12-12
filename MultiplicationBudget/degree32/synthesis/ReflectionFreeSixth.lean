import Mathlib.Tactic

namespace MF25.ReflectionFreeSixth

variable {K : Type*} [Field K] [CharZero K]

theorem surviving_direction (u v r d s t c : K) (hu : u = 5 / 2 * v)
    (hd : d ^ 3 * v = 0) (hs : s ^ 3 * v = 0) (ht : t ^ 2 * v = 0)
    (h₁ : (2 * c - 1 / 3) * r = 0) (h₂ : (1 - 36 * c) * r = 0)
    (hne : u ≠ 0 ∨ v ≠ 0 ∨ r ≠ 0) :
    u ≠ 0 ∧ v ≠ 0 ∧ r = 0 ∧ d = 0 ∧ s = 0 ∧ t = 0 := by
  have hr : r = 0 := by linear_combination -(18 * h₁ + h₂) / 5
  have hv : v ≠ 0 := by
    intro hz
    simp [hu, hz, hr] at hne
  have hnu : u ≠ 0 := hu.symm ▸ mul_ne_zero (by norm_num : (5 / 2 : K) ≠ 0) hv
  refine ⟨hnu, hv, hr, ?_, ?_, ?_⟩
  · by_contra h
    exact mul_ne_zero (pow_ne_zero 3 h) hv hd
  · by_contra h
    exact mul_ne_zero (pow_ne_zero 3 h) hv hs
  · by_contra h
    exact mul_ne_zero (pow_ne_zero 2 h) hv ht

/-- For x nonzero the four rows are linear in c*r, c*x², r and x². -/
theorem vanishing_pair (x r c : K)
    (h₁ : x * (90 * c * x ^ 2 - 10 * r - 7 * x ^ 2) = 0)
    (h₂ : -54 * c * r + 9 * r + x ^ 2 = 0)
    (h₃ : 108 * c * r + 27 * c * x ^ 2 - 3 * r - x ^ 2 = 0)
    (h₄ : x * (-270 * c * r + 36 * c * x ^ 2 + 10 * r - 3 * x ^ 2) = 0) :
    x = 0 ∧ r = 0 := by
  have hx : x = 0 := by
    by_contra hn
    have ha := (mul_eq_zero.mp h₁).resolve_left hn
    have hb := (mul_eq_zero.mp h₄).resolve_left hn
    apply pow_ne_zero 2 hn
    linear_combination (-33 * ha - 56 * h₂ + 62 * h₃ + 36 * hb) / 5
  rw [hx] at h₂ h₃
  exact ⟨hx, by linear_combination (2 * h₂ + h₃) / 15⟩

theorem pole_leading (d beta : K) (h₁ : 3 * d ^ 2 * beta = d ^ 3 / 9)
    (h₂ : 5 * d ^ 2 / 54 + (4 * d / 5) * (5 * d / 54) -
      4 / 3 * (-d ^ 2 / 36) - d * beta = 0) : d = 0 := by
  by_contra hn
  apply pow_ne_zero 3 hn
  linear_combination 6 * d * h₂ + 2 * h₁

#print axioms surviving_direction
#print axioms vanishing_pair
#print axioms pole_leading

end MF25.ReflectionFreeSixth
