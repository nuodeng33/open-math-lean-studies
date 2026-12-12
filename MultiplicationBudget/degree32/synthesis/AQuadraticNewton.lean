import Mathlib.Tactic

namespace MF25.AQuadraticNewton

/-- Before the ninth power, use the shifted exponent bounds. Beyond it,
use the separate lower bounds on the first two exponents. -/
theorem weight_bound (a b c i j k : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hk : 0 ≤ k) (hi : 1 ≤ i) (hj : 6 ≤ j)
    (hi' : 10 ≤ i + k) (hj' : 24 ≤ j + 2*k) :
    let W := i*a + j*b + k*c
    let L := a + 6*b + 9*min c (a + 2*b)
    L ≤ W ∧ (W = L → c < a + 2*b → i = 1 ∧ j = 6 ∧ k = 9) ∧
      (W = L → a + 2*b < c → i = 10 ∧ j = 24 ∧ k = 0) := by
  intro W L
  have h1 := mul_nonneg (sub_nonneg.mpr hi) ha.le
  have h2 := mul_nonneg (sub_nonneg.mpr hj) hb.le
  have h3 := mul_nonneg (sub_nonneg.mpr hi') ha.le
  have h4 := mul_nonneg (sub_nonneg.mpr hj') hb.le
  rcases le_or_gt c (a + 2*b) with hlow | hhigh
  · unfold W L
    rw [min_eq_left hlow]
    refine ⟨?_, ?_, fun _ h => False.elim (not_lt_of_ge hlow h)⟩
    · rcases le_or_gt k 9 with h | h
      · linarith only [h3, h4, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hlow)]
      · linarith only [h1, h2, mul_pos (sub_pos.mpr h) hc]
    · intro he hlt
      have h9 : k = 9 := by
        rcases lt_trichotomy k 9 with h | h | h
        · linarith only [he, h3, h4, mul_pos (sub_pos.mpr h) (sub_pos.mpr hlt)]
        · exact h
        · linarith only [he, h1, h2, mul_pos (sub_pos.mpr h) hc]
      rw [h9] at he
      refine ⟨?_, ?_, h9⟩
      · by_contra hn
        linarith only [he, h2, mul_pos (sub_pos.mpr (lt_of_le_of_ne hi (Ne.symm hn))) ha]
      · by_contra hn
        linarith only [he, h1, mul_pos (sub_pos.mpr (lt_of_le_of_ne hj (Ne.symm hn))) hb]
  · unfold W L
    rw [min_eq_right hhigh.le]
    refine ⟨?_, fun _ h => False.elim (not_lt_of_ge hhigh.le h), ?_⟩
    · linarith only [h3, h4, mul_nonneg hk (sub_nonneg.mpr hhigh.le)]
    · intro he _
      have h0 : k = 0 := by
        by_contra hn
        linarith only [he, h3, h4, mul_pos (lt_of_le_of_ne hk (Ne.symm hn)) (sub_pos.mpr hhigh)]
      subst k
      refine ⟨?_, ?_, rfl⟩
      · by_contra hn
        have hi10 : 10 < i := by omega
        linarith only [he, h4, mul_pos (sub_pos.mpr hi10) ha]
      · by_contra hn
        have hj24 : 24 < j := by omega
        linarith only [he, h3, mul_pos (sub_pos.mpr hj24) hb]

/-- At the tied weight both shifted lower bounds must be sharp. -/
theorem tied_weight (a b c i j k : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hc : c = a + 2*b) (hi : 12 ≤ i + k) (hj : 30 ≤ j + 2*k) :
    12*a + 30*b ≤ i*a + j*b + k*c ∧
      (i*a + j*b + k*c = 12*a + 30*b → i + k = 12 ∧ j + 2*k = 30) := by
  subst c
  have h1 := mul_nonneg (sub_nonneg.mpr hi) ha.le
  have h2 := mul_nonneg (sub_nonneg.mpr hj) hb.le
  constructor
  · linarith only [h1, h2]
  · intro he
    constructor
    · by_contra hn
      linarith only [he, h2, mul_pos (sub_pos.mpr (lt_of_le_of_ne hi (Ne.symm hn))) ha]
    · by_contra hn
      linarith only [he, h1, mul_pos (sub_pos.mpr (lt_of_le_of_ne hj (Ne.symm hn))) hb]

#print axioms weight_bound
#print axioms tied_weight

end MF25.AQuadraticNewton
