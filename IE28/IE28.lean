import BorderedLimit

namespace IE28

/-- Uniform exclusion after analytic division. Normalize by the larger
coordinate, so the estimate also covers unbounded b / ε. -/
theorem quadrant_root {m : ℕ} {ε b G R c C : ℝ} (he : 0 < ε) (hb : 0 ≤ b)
    (hC : 0 ≤ C) (hc : C * max ε b < c)
    (hmain : c * (ε^m + b^m) ≤ |G - R|)
    (herr : |R| ≤ C * (max ε b)^(m+1))
    (hroot : (b - ε) * G = 0) : b = ε := by
  rcases mul_eq_zero.mp hroot with h | h
  · exact sub_eq_zero.mp h
  have hp : 0 < max ε b := lt_of_lt_of_le he (le_max_left _ _)
  have hc' : 0 < c := lt_of_le_of_lt (mul_nonneg hC hp.le) hc
  have ht : (max ε b)^m ≤ ε^m + b^m := by
    rcases le_total b ε with hle | hle
    · rw [max_eq_left hle]
      exact le_add_of_nonneg_right (pow_nonneg hb _)
    · rw [max_eq_right hle]
      exact le_add_of_nonneg_left (pow_nonneg he.le _)
  have ht' : C * (max ε b)^(m+1) < c * (ε^m + b^m) := by
    rw [pow_succ', ← mul_assoc]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hc (pow_pos hp m))
      (mul_le_mul_of_nonneg_left ht hc'.le)
  rw [h, zero_sub, abs_neg] at hmain
  exact False.elim ((not_lt_of_ge (hmain.trans herr)) ht')

end IE28

#print axioms IE28.quadrant_root
