import Mathlib.Tactic

namespace MF25.QuarterRank

open Matrix

theorem determinant :
    (!![-4, -16, 24; 150, 552, -862; 182, 345, -788] : Matrix (Fin 3) (Fin 3) ℤ).det = 152 := by
  rw [Matrix.det_fin_three]
  decide

theorem first_minor {R : Type*} [CommRing R] (a : R) :
    (-4 * a) * (-2 * a ^ 4) - 9 * a ^ 2 * (4 * a ^ 3) = -28 * a ^ 5 := by
  ring

theorem second_minor {R : Type*} [CommRing R] (a b : R) :
    (4 * a ^ 3) * (-9 * a ^ 5) - (2 * a ^ 4 - b) * (-2 * a ^ 4 - b) =
      -32 * a ^ 8 - b ^ 2 := by
  ring

theorem common_zero {F : Type*} [Field F] [CharZero F] (a b : F)
    (h₁ : (-4 * a) * (-2 * a ^ 4) - 9 * a ^ 2 * (4 * a ^ 3) = 0)
    (h₂ : (4 * a ^ 3) * (-9 * a ^ 5) - (2 * a ^ 4 - b) * (-2 * a ^ 4 - b) = 0) :
    a = 0 ∧ b = 0 := by
  rw [first_minor] at h₁
  have ha : a = 0 := by
    by_contra h
    exact mul_ne_zero (by norm_num : (-28 : F) ≠ 0) (pow_ne_zero 5 h) h₁
  rw [second_minor, ha] at h₂
  refine ⟨ha, ?_⟩
  by_contra h
  exact pow_ne_zero 2 h (by simpa using h₂)

theorem dimension_bound (r d : ℕ) (hd : 3 - r ≤ d) :
    12 + 8 ≤ 15 + d + 2 + r := by
  omega

#print axioms determinant
#print axioms first_minor
#print axioms second_minor
#print axioms common_zero
#print axioms dimension_bound

end MF25.QuarterRank
