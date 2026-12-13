import Mathlib.Tactic

namespace MF25.ARealNorm

theorem parity (I e a H J χ : ℤ) (ha : a = 1 ∨ a = -1) (hh : H = 1 ∨ H = -1)
    (hi : (2*I - (2-e-a-H+2*χ+J)) % 4 = 0) (hj : (J-e) % 4 = 0) :
    I % 2 = ((1-a)/2 + (1-H)/2 + χ) % 2 := by
  rcases ha with rfl | rfl <;> rcases hh with rfl | rfl <;> omega

theorem negative_product (C X Y S T : ℝ) (hs : S ≠ 0) (ht : T ≠ 0) (hc : 0 < C) :
    (C*X*S^2)*(Y*T^2) < 0 ↔ X*Y < 0 := by
  have hp : 0 < C*(S*T)^2 := mul_pos hc (sq_pos_of_ne_zero (mul_ne_zero hs ht))
  have he : (C*X*S^2)*(Y*T^2) = (C*(S*T)^2)*(X*Y) := by ring
  rw [he, mul_neg_iff]
  simp [hp, not_lt_of_ge hp.le]

theorem same_sign (f c M t : ℝ) (hf : f ≠ 0) (hc : c ≠ 0) (hm : M ≠ 0) (ht : t ≠ 0) :
    0 < (f^5 * (-t)^5 * (-c/f) * (M/f^6)) * (t*c*M) := by
  have he : (f^5 * (-t)^5 * (-c/f) * (M/f^6)) * (t*c*M) =
      (t^3*c*M/f)^2 := by
    field_simp
  rw [he]
  exact sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 ht) hc) hm) hf)

#print axioms parity
#print axioms negative_product
#print axioms same_sign

end MF25.ARealNorm
