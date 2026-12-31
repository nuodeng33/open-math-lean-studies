import CubicGate

namespace CubicReturn
open Finset

theorem oneBand {p : ℕ → ℝ} {L : ℕ} {f : ℝ} (hL : 0 < L)
    (hu : p 1 ≤ 1) (hf : f ≤ p (2^L)) :
    ∃ j : ℕ, j < L ∧ (L : ℝ) * (p (2^j) - p (2^(j+1))) ≤ 1 - f := by
  have hh := sum_range_sub' (fun j => p (2^j)) L
  by_contra! h
  have he : ∑ _j ∈ range L, (1-f) < ∑ j ∈ range L, (L:ℝ) * (p (2^j) - p (2^(j+1))) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hL.ne') fun i hi => h i (mem_range.mp hi)
  rw [← mul_sum, sum_const, card_range, nsmul_eq_mul] at he
  simp only [hh, pow_zero] at he
  have hpos : 0 < (L:ℝ) := by exact_mod_cast hL
  have h0 := lt_of_mul_lt_mul_left he hpos.le
  linarith

theorem bandBudget {L : ℕ} {f p q δ : ℝ} (hL : 0 < L)
    (h : (L:ℝ)*(p-q) ≤ 1-f) (hδ : 0 ≤ δ)
    (h0 : 4*(1-f) ≤ (L:ℝ)*δ^2) : 2*Real.sqrt (p-q) ≤ δ := by
  have hpos : 0 < (L:ℝ) := by exact_mod_cast hL
  by_cases hq : q < p
  · have hh : 4*(p-q) ≤ δ^2 := by
      apply le_of_mul_le_mul_left _ hpos
      linarith
    have hy := Real.sq_sqrt (show 0 ≤ p-q by linarith)
    nlinarith [Real.sqrt_nonneg (p-q)]
  · rw [Real.sqrt_eq_zero_of_nonpos (show p-q ≤ 0 by linarith),mul_zero]
    exact hδ

theorem twoBlocks {a b p q : ℝ} (h₁ : a^2 ≤ p) (h₂ : b^2 ≤ 1-p)  :
    a*Real.sqrt (p-q)+Real.sqrt (p-q)*b ≤ 2*Real.sqrt (p-q) := by
  have hh := Real.sqrt_nonneg (p-q)
  have he : a ≤ 1 := by nlinarith [sq_nonneg b]
  have ht : b ≤ 1 := by nlinarith [sq_nonneg a]
  nlinarith

end CubicReturn
