import Mathlib.Tactic

namespace MF25.ReflectionBalanced31

/-- Elimination of V and C yields the cubic over any commutative ring. -/
theorem derive_cubic {R : Type*} [CommRing R] (A D F V C : R)
    (hf : F = 15 * A ^ 3 + 16 * A ^ 2 * D + 7 * A * D ^ 2 + 21 * D ^ 3)
    (hv : V = 15 * A ^ 3 + 17 * A ^ 2 * D + 18 * A * D ^ 2 + 9 * D ^ 3)
    (hc : F + 8 * C = 0)
    (he : 18 * A ^ 3 + 11 * A ^ 2 * D + 29 * A * D ^ 2 + 9 * D ^ 3 - 2 * V - 8 * C = 0) :
    3 * A ^ 3 - 7 * A ^ 2 * D + 12 * D ^ 3 = 0 := by
  linear_combination he + hc - hf + 2 * hv

/-- The homogeneous Bézout identity modulo 31 puts A^4 in the ideal
of the two forms. The quadratic then forces D to vanish. -/
theorem only_zero {K : Type*} [Field K] [CharP K 31] (A D : K)
    (hq : 13 * A ^ 2 + 5 * A * D - 4 * D ^ 2 = 0)
    (hc : 3 * A ^ 3 - 7 * A ^ 2 * D + 12 * D ^ 3 = 0) :
    A = 0 ∧ D = 0 := by
  have h31 : (31 : K) = 0 := by simpa using CharP.cast_eq_zero K 31
  have h4 : A ^ 4 = 0 := by
    linear_combination (5 * A ^ 2 - 12 * A * D - 8 * D ^ 2) * hq -
      (11 * A + 13 * D) * hc -
      (A ^ 4 - 3 * A ^ 3 * D - 3 * A ^ 2 * D ^ 2 - 4 * A * D ^ 3 - 4 * D ^ 4) * h31
  have ha : A = 0 := by
    by_contra hn
    exact pow_ne_zero 4 hn h4
  rw [ha] at hq
  have h2 : D ^ 2 = 0 := by linear_combination -8 * hq - D ^ 2 * h31
  refine ⟨ha, ?_⟩
  by_contra hn
  exact pow_ne_zero 2 hn h2

#print axioms derive_cubic
#print axioms only_zero

end MF25.ReflectionBalanced31
