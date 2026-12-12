import Mathlib.Tactic

namespace MF25.QuarterPoleOrders

/-- A strict drop in the tied case is excluded separately on the interior
and on each of the two axes. Positivity of Y rules out the origin. -/
theorem mixed_pole_order (C L H Y : ℕ) (hy : 0 < Y)
    (hub : Y ≤ max (2 * (C + L)) (2 * H))
    (hcl : 2 * (C + L) > 2 * H → Y = 2 * (C + L))
    (hh : 2 * H > 2 * (C + L) → Y = 2 * H)
    (hboth : C + L = H → Y < 2 * H → C > 0 → L > 0 → False)
    (hc : C + L = H → Y < 2 * H → C > 0 → L = 0 → False)
    (hl : C + L = H → Y < 2 * H → C = 0 → L > 0 → False) :
    Y = 2 * max (C + L) H ∧ Even Y := by
  have he : Y = 2 * max (C + L) H := by
    rcases lt_trichotomy (C + L) H with hlt | heq | hgt
    · rw [max_eq_right hlt.le]
      exact hh (by omega)
    · rw [max_eq_right heq.le]
      by_contra hne
      have hdrop : Y < 2 * H := by omega
      by_cases hC : C = 0
      · exact hl heq hdrop hC (by omega)
      by_cases hL : L = 0
      · exact hc heq hdrop (by omega) hL
      exact hboth heq hdrop (by omega) (by omega)
    · rw [max_eq_left hgt.le]
      exact hcl (by omega)
  exact ⟨he, max (C + L) H, by omega⟩

/-- Each local mass e i * f i contributes an even summand. -/
theorem even_total {ι : Type*} (s : Finset ι) (e f : ι → ℕ)
    (h : ∀ i ∈ s, Odd (f i) → Even (e i)) :
    Even (∑ i ∈ s, e i * f i) := by
  apply even_iff_two_dvd.mpr
  apply Finset.dvd_sum
  intro i hi
  rcases Nat.even_or_odd (f i) with hf | hf
  · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp hf) _
  · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp (h i hi hf)) _

#print axioms mixed_pole_order
#print axioms even_total

end MF25.QuarterPoleOrders
