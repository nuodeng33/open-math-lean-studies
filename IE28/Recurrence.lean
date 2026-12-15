import ResidueSign
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace IE28

noncomputable def expNegCoeff (j : ℕ) : ℝ :=
  (-1 : ℝ)^j / Nat.factorial j

/-- The two scalar equations in the eleven-site recurrence, through order ten.
The input sequences are the coefficients of V and F, respectively. -/
def SatisfiesRecurrence (u : ℝ) (v f : ℕ → ℝ) : Prop :=
  v 0 = 1 ∧ f 0 = 1 ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 10 →
      v k = 11 / (11 - (k : ℝ)) *
        (expNegCoeff k + u * ∑ i ∈ Finset.range k, f i * expNegCoeff (k - 1 - i))) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 10 →
      f k = -1 / (11 * (k : ℝ)) *
        ∑ j ∈ Finset.range k,
          ((11 * (k - (j + 1)) + (j + 1) : ℕ) : ℝ) * v (j + 1) * f (k - (j + 1)))

set_option maxHeartbeats 3000000 in
/-- Coefficient verification before specializing the real parameter u. -/
theorem recurrence_mark_eq {u : ℝ} {v f : ℕ → ℝ}
    (h : SatisfiesRecurrence u v f) :
    (Nat.factorial 11 : ℝ) * u * f 10 = scaledMark u / 354375000 := by
  obtain ⟨_, hf0, hV, hF⟩ := h
  have hv1 : v 1 = -(11 / 10) + (11 / 10) * u := by
    rw [hV 1 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hf0]
    ring
  have hf1 : f 1 = (1 / 10) - (1 / 10) * u := by
    rw [hF 1 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hv1, hf0]
    ring
  have hv2 : v 2 = (11 / 18) - (11 / 10) * u - (11 / 90) * u^2 := by
    rw [hV 2 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hf0, hf1]
    ring
  have hf2 : f 2 = (1 / 225) - (1 / 50) * u + (16 / 225) * u^2 := by
    rw [hF 2 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hv1, hv2, hf0, hf1]
    ring
  have hv3 : v 3 = -(11 / 48) + (1001 / 1800) * u + (11 / 100) * u^2 + (22 / 225) * u^3 := by
    rw [hV 3 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hf0, hf1, hf2]
    ring
  have hf3 : f 3 = (1 / 6000) - (17 / 9000) * u + (8 / 375) * u^2 - (307 / 4500) * u^3 := by
    rw [hF 3 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hv1, hv2, hv3, hf0, hf1, hf2]
    ring
  have hv4 : v 4 = (11 / 168) - (3421 / 18000) * u - (451 / 9000) * u^2 - (88 / 1125) * u^3 - (3377 / 31500) * u^4 := by
    rw [hV 4 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hf0, hf1, hf2, hf3]
    ring
  have hf4 : f 4 = -(1 / 1890000) - (11 / 90000) * u + (52 / 16875) * u^2 - (307 / 11250) * u^3
      + (142859 / 1890000) * u^4 := by
    rw [hF 4 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hv1, hv2, hv3, hv4, hf0, hf1, hf2, hf3]
    ring
  have hv5 : v 5 = -(11 / 720) + (281237 / 5670000) * u + (2783 / 180000) * u^2
      + (1606 / 50625) * u^3 + (3377 / 45000) * u^4 + (1571449 / 11340000) * u^5 := by
    rw [hV 5 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hf0, hf1, hf2, hf3, hf4]
    ring
  have hf5 : f 5 = (1 / 1181250) - (59 / 11340000) * u + (1 / 3375) * u^2 - (2149 / 405000) * u^3
      + (142859 / 3780000) * u^4 - (326083 / 3543750) * u^5 := by
    rw [hF 5 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hv1, hv2, hv3, hv4, hv5, hf0, hf1, hf2, hf3, hf4]
    ring
  have hv6 : v 6 = (11 / 3600) - (334213 / 31500000) * u - (207163 / 56700000) * u^2
      - (737 / 84375) * u^3 - (6754 / 253125) * u^4 - (1571449 / 18900000) * u^5
      - (3586913 / 17718750) * u^6 := by
    rw [hV 6 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hf0, hf1, hf2, hf3, hf4, hf5]
    ring
  have hf6 : f 6 = -(2011 / 10206000000) - (29 / 94500000) * u + (22 / 1063125) * u^2
      - (307 / 450000) * u^3 + (1571449 / 170100000) * u^4 - (326083 / 5906250) * u^5
      + (308030453 / 2551500000) * u^6 := by
    rw [hF 6 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hv1, hv2, hv3, hv4, hv5, hv6, hf0, hf1, hf2, hf3, hf4, hf5]
    ring
  have hv7 : v 7 = -(11 / 20160) + (79894639 / 40824000000) * u + (806443 / 1134000000) * u^2
      + (1573 / 850500) * u^3 + (104687 / 16200000) * u^4 + (17285939 / 680400000) * u^5
      + (3586913 / 35437500) * u^6 + (3388334983 / 10206000000) * u^7 := by
    rw [hV 7 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hf0, hf1, hf2, hf3, hf4, hf5, hf6]
    ring
  have hf7 : f 7 = (3217 / 51030000000) + (4117 / 204120000000) * u + (19 / 15187500) * u^2
      - (110213 / 1701000000) * u^3 + (10142989 / 6804000000) * u^4
      - (17282399 / 1063125000) * u^5 + (308030453 / 3645000000) * u^6
      - (1735104967 / 10206000000) * u^7 := by
    rw [hF 7 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hf0, hf1, hf2, hf3, hf4, hf5, hf6]
    ring
  have hv8 : v 8 = (11 / 120960) - (2374823 / 7290000000) * u - (73713673 / 612360000000) * u^2
      - (34529 / 106312500) * u^3 - (6176533 / 5103000000) * u^4 - (36143327 / 6804000000) * u^5
      - (82498999 / 3189375000) * u^6 - (3388334983 / 25515000000) * u^7
      - (19086154637 / 30618000000) * u^8 := by
    rw [hV 8 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7]
    ring
  have hf8 : f 8 = -(1714003 / 64297800000000) - (2399 / 255150000000) * u
      + (293 / 8201250000) * u^2 - (212137 / 42525000000) * u^3
      + (191288201 / 1071630000000) * u^4 - (33586549 / 10631250000) * u^5
      + (9548944043 / 328050000000) * u^6 - (1735104967 / 12757500000) * u^7
      + (8346912394747 / 32148900000000) * u^8 := by
    rw [hF 8 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7]
    ring
  have hv9 : v 9 = -(11 / 725760) + (6643377697 / 128595600000000) * u
      + (38122909 / 2041200000000) * u^2 + (5766541 / 114817500000) * u^3
      + (1009723 / 5315625000) * u^4 + (3713333987 / 4286520000000) * u^5
      + (3586913 / 787500000) * u^6 + (125368394371 / 4592700000000) * u^7
      + (19086154637 / 102060000000) * u^8 + (91816036342217 / 64297800000000) * u^9 := by
    rw [hV 9 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8]
    ring
  have hf9 : f 9 = (7162033 / 428652000000000) + (84743 / 20093062500000) * u
      + (613 / 63787500000) * u^2 - (13421119 / 45927000000000) * u^3
      + (305289683 / 17860500000000) * u^4 - (1528351021 / 3348843750000) * u^5
      + (14477431291 / 2187000000000) * u^6 - (123192452657 / 2296350000000) * u^7
      + (8346912394747 / 35721000000000) * u^8 - (143627095922929 / 321489000000000) * u^9 := by
    rw [hF 9 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8]
    ring
  have hv10 : v 10 = (11 / 3628800) - (11012525051 / 1285956000000000) * u
      - (1830262159 / 642978000000000) * u^2 - (4184323 / 574087500000) * u^3
      - (175573607 / 6561000000000) * u^4 - (12890596147 / 107163000000000) * u^5
      - (132715781 / 209302734375) * u^6 - (179581754099 / 45927000000000) * u^7
      - (19086154637 / 656100000000) * u^8 - (91816036342217 / 321489000000000) * u^9
      - (1579898055152219 / 321489000000000) * u^10 := by
    rw [hV 10 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9]
    ring
  have hf10 : f 10 = -(26512721 / 1285956000000000) - (1837559 / 642978000000000) * u
      - (1019 / 287043750000) * u^2 - (156877 / 6561000000000) * u^3
      + (142430423 / 107163000000000) * u^4 - (351843557 / 6697687500000) * u^5
      + (51441085651 / 45927000000000) * u^6 - (64198883779 / 4592700000000) * u^7
      + (8346912394747 / 80372250000000) * u^8 - (143627095922929 / 321489000000000) * u^9
      + 1 * u^10 := by
    rw [hF 10 (by decide) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [expNegCoeff, Nat.factorial, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9]
    ring
  rw [hf10]
  norm_num [scaledMark, Nat.factorial]
  ring

theorem recurrence_mark_neg {u : ℝ} {v f : ℕ → ℝ}
    (hu : 0 < u) (hn : (Nat.factorial 11 : ℝ) * u^11 = 1)
    (h : SatisfiesRecurrence u v f) :
    (Nat.factorial 11 : ℝ) * u * f 10 < 0 := by
  rw [recurrence_mark_eq h]
  exact scaledMark_neg hu hn

end IE28

#print axioms IE28.recurrence_mark_eq
#print axioms IE28.recurrence_mark_neg
