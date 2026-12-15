import BorderedLimit

open Filter
open scoped Topology

namespace IE28

/-- Retain the order of the two limits. At each fixed cluster, a putative
sequence of solutions may have its own nontrivial indexing filter. -/
theorem two_scale_exclusion {α β : Type*} {l : Filter α} {k : Filter β} [k.NeBot]
    {u : ℝ} {v f : ℕ → ℝ} {U : α → ℝ}
    (hu : 0 < u) (hn : (Nat.factorial 11 : ℝ) * u^11 = 1)
    (hr : SatisfiesRecurrence u v f)
    (hU : Tendsto U l (𝓝 ((Nat.factorial 11 : ℝ) * u * f 10))) :
    ∀ᶠ a in l, ¬ ∃ η h y s : β → ℝ, Tendsto s k (𝓝 (U a)) ∧
      (∀ᶠ i in k, 0 < η i ∧ 0 < h i ∧ y i ^ 12 = η i * h i * s i) := by
  filter_upwards [hU.eventually (eventually_lt_nhds (recurrence_mark_neg hu hn hr))]
    with a ha
  rintro ⟨η, h, y, s, hs, he⟩
  obtain ⟨i, ⟨hi, hj, eq⟩, hneg⟩ := (he.and (hs.eventually (eventually_lt_nhds ha))).exists
  have bad := mul_neg_of_pos_of_neg (mul_pos hi hj) hneg
  rw [← eq] at bad
  exact (not_lt_of_ge (by positivity : 0 ≤ y i ^ 12)) bad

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

#print axioms IE28.two_scale_exclusion
#print axioms IE28.quadrant_root
