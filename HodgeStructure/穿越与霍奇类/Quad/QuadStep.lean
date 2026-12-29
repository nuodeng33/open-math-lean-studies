import QuadRows

noncomputable section
namespace FourEnds

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {v : ℕ → ℕ → V}

theorem left_eq (h : Rows v) (i j : ℕ) (he : i+j ≤ 18) :
    v (i+5) (j+1) =
      ((-(33-2*(j:ℚ)) * (5-2*i) - (5-2*i)*(2+2*j)) / scale i j) • v (i+1) j +
      (((33-2*(j:ℚ)) * (2+2*i) + (5-2*i)*(5-2*j)) / scale i j) • v i (j+1) := by
  rw [div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,← smul_add,← left h i j he,
      inv_smul_smul₀ (scale_pos i j he)]

theorem right_eq (h : Rows v) (i j : ℕ) (he : i+j ≤ 18) :
    v (i+1) (j+5) =
      ((-(5-2*(j:ℚ)) * (5-2*i) - (33-2*i)*(2+2*j)) / (16 * scale i j)) • v (i+1) j +
      (((5-2*(j:ℚ)) * (2+2*i) + (33-2*i)*(5-2*j)) / (16 * scale i j)) • v i (j+1) := by
  rw [div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,← smul_add,← right h i j he,
      inv_smul_smul₀ (mul_ne_zero (by decide) (scale_pos i j he))]

theorem pure_left (h : Rows v) (i : ℕ) (he : i ≤ 19) :
    v (i+5) 0 = -v i 0 + (80:ℚ) • v (i+1) 4 := by
  have ht := h.dy 0 i (by omega)
  norm_num at ht
  linear_combination (norm := module) (1/7:ℚ) • ht

theorem pure_right (h : Rows v) (i : ℕ) (he : i ≤ 19) :
    v 0 (i+5) = (1/16:ℚ) • v 0 i + (5/16:ℚ) • v 4 (i+1) := by
  have ht := h.dx 0 i (by omega)
  norm_num at ht
  linear_combination (norm := module) (-1/112:ℚ) • ht

theorem step (h : Rows v) (h0 : ∀ i j, i ≤ 4 → j ≤ 4 → v i j = 0)
    (i j : ℕ) (he : i+j ≤ 24)
    (ih : ∀ a b : ℕ, a+b < i+j → v a b = 0) (hi : 0 < i) (hj : 0 < j) :
    v i j = 0 := by
  by_cases hx : 5 ≤ i
  · obtain ⟨u, rfl⟩ : ∃ u : ℕ, i = u+5 := ⟨i-5,by omega⟩
    obtain ⟨w, rfl⟩ : ∃ w : ℕ, j = w+1 := ⟨j-1,by omega⟩
    rw [left_eq h u w (by omega),ih (u+1) w (by omega),ih u (w+1) (by omega)]
    simp
  by_cases hy : 5 ≤ j
  · obtain ⟨u, rfl⟩ : ∃ u : ℕ, i = u+1 := ⟨i-1,by omega⟩
    obtain ⟨w, rfl⟩ : ∃ w : ℕ, j = w+5 := ⟨j-5,by omega⟩
    rw [right_eq h u w (by omega),ih (u+1) w (by omega),ih u (w+1) (by omega)]
    simp
  exact h0 _ _ (by omega) (by omega)

theorem exhausted (h : Rows v) (h0 : ∀ i j, i ≤ 4 → j ≤ 4 → v i j = 0)
    (i j : ℕ) (he : i+j ≤ 24) : v i j = 0 := by
  suffices ∀ n a b : ℕ, a+b ≤ n → a+b ≤ 24 → v a b = 0 from this 24 i j he he
  intro n
  induction n with
  | zero => intro a b ha _; exact h0 _ _ (by omega) (by omega)
  | succ n hind =>
    intro a b hn hd
    have ih : ∀ i j : ℕ, i+j < a+b → v i j = 0 :=
      fun _ _ _ => hind _ _ (by omega) (by omega)
    by_cases hx : 0 < a
    · by_cases hy : 0 < b
      · exact step h h0 _ _ hd ih hx hy
      obtain rfl : b = 0 := by omega
      by_cases ha : 5 ≤ a
      · obtain ⟨u, rfl⟩ : ∃ u : ℕ, a = u+5 := ⟨a-5,by omega⟩
        rw [pure_left h u (by omega),ih u 0 (by omega),
          step h h0 (u+1) 4 (by omega) (fun _ _ _ => ih _ _ (by omega)) (by omega) (by decide)]
        simp
      exact h0 _ _ (by omega) (by omega)
    obtain rfl : a = 0 := by omega
    by_cases hb : 5 ≤ b
    · obtain ⟨w, rfl⟩ : ∃ w : ℕ, b = w+5 := ⟨b-5,by omega⟩
      rw [pure_right h w (by omega),ih 0 w (by omega),
        step h h0 4 (w+1) (by omega) (fun _ _ _ => ih _ _ (by omega)) (by decide) (by omega)]
      simp
    exact h0 _ _ (by omega) (by omega)

end FourEnds
end