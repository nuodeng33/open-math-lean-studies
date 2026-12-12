import Mathlib.Tactic

namespace MF25.AQuadraticRegular

variable {K : Type*} [Field K] [CharZero K]

theorem exclusion (x S A D : K) (hx : x ≠ 0) (hs : S ≠ 0) (ha : A ≠ 0)
    (h₁ : (2*x^2 - 2*x + 1)*S^2*D = 0)
    (h₂ : (8*x^2 + 2*x - 1)*S^2*D = 0)
    (h₃ : 2*x^3*S*A - x*S^2*D/2 = 0) : False := by
  have hd : S^2*D = 0 := by
    linear_combination 2*h₁ - (2*x - 1)*(h₂ - 4*h₁)/5
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hx) hs) ha
  linear_combination h₃/2 + x*hd/4

theorem determinant (x a b c d : K)
    (ha : a = -5*x^2*(2*x+1)/2) (hb : b = 2*x^2*(2*x+1))
    (hc : c = -x^2*(x+3)*(2*x-1)/2) (hd : d = -2*x^2*(x-1)*(2*x+1)) :
    a*d - b*c = 4*x^4*(2*x+1)*(3*x^2-2) := by
  rw [ha, hb, hc, hd]
  ring

theorem nonzero_entry (x b c : K) (hx : x ≠ 0)
    (hb : b = 2*x^2*(2*x+1)) (hc : c = -x^2*(x+3)*(2*x-1)/2) :
    b ≠ 0 ∨ c ≠ 0 := by
  by_cases hz : b = 0
  · rw [hz] at hb
    have h := (mul_eq_zero.mp hb.symm).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hx))
    have he : x = -1/2 := by linear_combination h/2
    right
    rw [hc, he]
    norm_num
  exact Or.inl hz

theorem weight_bound (a b j k : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hk : 0 ≤ k) (hj : 6 ≤ j) (hjk : 24 ≤ j + 2*k) :
    let W := j*b + k*a
    let L := 6*b + 9*min a (2*b)
    L ≤ W ∧ (W = L → a < 2*b → j = 6 ∧ k = 9) ∧
      (W = L → a > 2*b → j = 24 ∧ k = 0) ∧
      (W = L → a = 2*b → j + 2*k = 24) := by
  intro W L
  have h1 := mul_nonneg (sub_nonneg.mpr hj) hb.le
  have h2 := mul_nonneg (sub_nonneg.mpr hjk) hb.le
  unfold W L
  rcases lt_trichotomy a (2*b) with h | h | h
  · rw [min_eq_left h.le]
    refine ⟨?_, ?_, fun _ h' => (not_lt_of_ge h.le h').elim, fun _ h' => (h.ne h').elim⟩
    · rcases le_or_gt k 9 with hk9 | hk9
      · linarith only [h2, mul_nonneg (sub_nonneg.mpr hk9) (sub_nonneg.mpr h.le)]
      · linarith only [h1, mul_pos (sub_pos.mpr hk9) ha]
    · intro he _
      have hk9 : k = 9 := by
        rcases lt_trichotomy k 9 with hlt | heq | hgt
        · linarith only [he, h2, mul_pos (sub_pos.mpr hlt) (sub_pos.mpr h)]
        · exact heq
        · linarith only [he, h1, mul_pos (sub_pos.mpr hgt) ha]
      rw [hk9] at he
      exact ⟨mul_right_cancel₀ hb.ne' (by linarith only [he]), hk9⟩
  · rw [min_eq_left h.le, h]
    refine ⟨by linarith only [h2], fun _ h' => (lt_irrefl _ h').elim,
      fun _ h' => (lt_irrefl _ h').elim, ?_⟩
    intro he _
    exact mul_right_cancel₀ hb.ne' (by linarith only [he])
  · rw [min_eq_right h.le]
    refine ⟨?_, fun _ h' => (not_lt_of_ge h.le h').elim, ?_, fun _ h' => (h.ne h'.symm).elim⟩
    · linarith only [h2, mul_nonneg hk (sub_nonneg.mpr h.le)]
    · intro he _
      have hk0 : k = 0 := by
        by_contra hn
        linarith only [he, h2, mul_pos (lt_of_le_of_ne hk (Ne.symm hn)) (sub_pos.mpr h)]
      rw [hk0] at he
      exact ⟨mul_right_cancel₀ hb.ne' (by linarith only [he]), hk0⟩

#print axioms exclusion
#print axioms determinant
#print axioms nonzero_entry
#print axioms weight_bound

end MF25.AQuadraticRegular
