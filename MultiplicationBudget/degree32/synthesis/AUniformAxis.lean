import Mathlib.Tactic

namespace MF25.AUniformAxis

variable {K : Type*} [Field K] [CharZero K]

theorem first_rows (p T r : K) (h₁ : -3*r + 4*T - 3*p = 0)
    (h₂ : 8*p = 0) (h₃ : -4*T - 2*p = 0) : p = 0 ∧ T = 0 ∧ r = 0 := by
  have hp : p = 0 := by linear_combination h₂ / 8
  have ht : T = 0 := by linear_combination -(h₃ + 2*hp) / 4
  exact ⟨hp, ht, by linear_combination (4*ht - 3*hp - h₁) / 3⟩

theorem second_rows (p T r : K) (h₁ : -r/2 - 3*p/4 = 0)
    (h₂ : p/4 = 0) (h₃ : -T = 0) : p = 0 ∧ T = 0 ∧ r = 0 := by
  refine ⟨?_, neg_eq_zero.mp h₃, ?_⟩
  · linear_combination 4 * h₂
  · linear_combination -2 * h₁ - 6 * h₂

theorem odd_exclusion (k l : ℤ) (hk : Odd k) : 3*k ≠ 2*l := by
  obtain ⟨a, ha⟩ := hk
  omega

/-- Increasing the positive weight strictly dominates the base term
even if the other weight vanishes. -/
theorem strict_weight {Γ : Type*} [AddCommGroup Γ] [PartialOrder Γ] [IsOrderedAddMonoid Γ]
    (d p : Γ) (hd : 0 < d) (hp : 0 ≤ p) (n m N : ℕ) (hn : N < n) (hm : 1 ≤ m) :
    N • d + p < n • d + m • p := by
  have hmp : p ≤ m • p := by simpa using nsmul_le_nsmul_left hp hm
  exact add_lt_add_of_lt_of_le (nsmul_lt_nsmul_left hd hn) hmp

#print axioms first_rows
#print axioms second_rows
#print axioms odd_exclusion
#print axioms strict_weight

end MF25.AUniformAxis
