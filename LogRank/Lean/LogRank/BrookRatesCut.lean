module

public import LogRank.BrookRatesGram

/-! One simultaneous preimage and one simultaneous residual over all singular bands. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression Sobolev
open scoped Classical
variable {Z : Type} [Fintype Z] {d : ℕ} {f : Coef Z d} {a : ℝ}

theorem band_preimage (u : Coef Z d) (N : ℕ)
    (hf : ∀ i, N < band u N i → f i = 0)
    (h : ∀ i, band u N i ≤ N → |f i| * 16 ^ band u N i ≤ a) :
    ∃ C, diagonal f = (Q u)ᵀ * kernel u * C ∧ Cost C (a^2) := by
  refine RateGram.lift (kernel_rows u) (Arc.Sharp.axis (kernel u)).nn ?_
  intro i
  by_cases hi : band u N i ≤ N
  · have he := (band_le u hi i).mp le_rfl
    apply le_trans _ (mul_le_mul_of_nonneg_left he (sq_nonneg a))
    rw [reg,amp_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (by positivity) (h i hi) 2
  rw [hf i (lt_of_not_ge hi),zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (sq_nonneg a) ((Arc.Sharp.axis (kernel u)).nn i)

theorem band_residual (u : Coef Z d) (N : ℕ)
    (hf : ∀ i, band u N i = 0 → f i = 0)
    (h : ∀ i, 0 < band u N i → |f i| ≤ a * 16 ^ (band u N i - 1)) :
    Cost (diagonal f * ((Q u)ᵀ * kernel u)) (a^2) := by
  apply RateGram.left (kernel_rows u)
  intro i
  by_cases hi : band u N i = 0
  · rw [hf i hi,zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact sq_nonneg _
  have hn := band_bound u N i
  have he : (Arc.Sharp.axis (kernel u)).d i ≤ reg (band u N i - 1) := by
    apply le_of_not_ge
    rw [← band_le u (by omega : band u N i - 1 ≤ N) i]
    omega
  apply (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
  rw [reg,amp_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  simpa only [mul_pow,sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (h i (Nat.pos_of_ne_zero hi)) 2

end LogRank.Square.Fast.Brook
