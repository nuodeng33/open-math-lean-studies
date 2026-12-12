import Mathlib.Tactic

namespace MF25.AHorizontalIndex

variable {F : Type*} [Field F]

theorem exclusion [CharZero F] (r A V : F) (hr : r ≠ 0)
    (ha : 2 = -A) (hv : V = r) (he : V*(A-2) = -2*r) : False := by
  rw [hv] at he
  apply hr
  linear_combination (r*ha - he)/2

theorem index_scaling (ρ k K t : F) (hn : ρ ≠ 0) (hK : K = ρ^12*k) (ht : t = ρ^2) :
    K^8 * ρ^(-175 : ℤ) * ρ^71 = k^8 / t^4 := by
  rw [hK, ht, zpow_neg, show ρ^(175 : ℤ) = ρ^(175 : ℕ) by exact zpow_natCast ρ 175]
  field_simp

theorem power_sign (e : ℕ) (he : 0 < e) (x : ℝ) (hx : x ≠ 0) :
    (x < 0 ∧ Even e → x^(e-1) < 0) ∧ (Odd e → 0 < x^(e-1)) := by
  constructor
  · rintro ⟨hneg, hev⟩
    exact (Nat.Even.sub_odd he hev odd_one).pow_neg hneg
  · intro ho
    exact (Nat.Odd.sub_odd ho odd_one).pow_pos hx

#print axioms exclusion
#print axioms index_scaling
#print axioms power_sign

end MF25.AHorizontalIndex
