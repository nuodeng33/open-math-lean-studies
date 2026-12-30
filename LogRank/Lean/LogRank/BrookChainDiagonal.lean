module

public import LogRank.BrookChainInduction
public import LogRank.BrookRatesGram

/-! Passage of a diagonal contraction through a rectangular singular frame.
Zero singular values are allowed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {I J L T : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype T]
    {m n h : ℕ}

namespace ChainBound
variable {K : Matrix I I ℝ} {w s : I → ℝ}

omit [Fintype I] in
theorem square_le (hw : ∀ i, |w i| ≤ 1) (i : I) : (w i)^2 ≤ 1 := by
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hw i) 2

theorem diagonal_cost (hw : ∀ i, |w i| ≤ 1) : Cost (diagonal w) 1 := by
  intro x
  rw [one_mul, en_sum, en_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (square_le hw i)

theorem zero_row (hk : K * Kᵀ = diagonal s) (i j : I) (hi : s i = 0) :
    K i j = 0 := by
  have h : (∑ z, (K i z)^2) = 0 := by
    simpa only [Matrix.mul_apply, diagonal_apply_eq, transpose_apply, ← sq, hi] using
      congrArg (fun M : Matrix I I ℝ => M i i) hk
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h j
    (mem_univ _))

theorem pass_diagonal (hk : K * Kᵀ = diagonal s) (hs : ∀ i, 0 ≤ s i)
    (hw : ∀ i, |w i| ≤ 1) :
    ∃ E : Matrix I I ℝ, diagonal w * K = K * E ∧ Cost E 1 := by
  let f (i : I) := w i * Real.sqrt (s i)
  let g (i : I) := (Real.sqrt (s i))⁻¹
  have hf (i : I) : (f i)^2 ≤ (1:ℝ)^2 * s i := by
    unfold f
    rw [mul_pow, Real.sq_sqrt (hs i), one_pow]
    exact mul_le_mul_of_nonneg_right (square_le hw i) (hs i)
  obtain ⟨C,hc,cc⟩ := RateGram.lift hk hs hf
  have cg : Cost (diagonal g * K) ((1:ℝ)^2) := by
    apply RateGram.left hk
    intro i
    unfold g
    rw [inv_pow, Real.sq_sqrt (hs i), one_pow]
    by_cases hi : s i = 0
    · rw [hi,mul_zero]; exact zero_le_one
    rw [inv_mul_cancel₀ hi]
  have hh := cc.comp cg (sq_nonneg _)
  rw [one_pow, one_mul] at hh
  refine ⟨C * (diagonal g * K), ?_, hh⟩
  rw [← Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, diagonal_mul_diagonal]
  ext i j
  rw [diagonal_mul, diagonal_mul]
  by_cases hi : s i = 0
  · rw [zero_row hk i j hi,mul_zero,mul_zero]
  have hp : 0 < Real.sqrt (s i) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hs i) (Ne.symm hi))
  simp only [f,g,mul_assoc (w i) (Real.sqrt _), mul_inv_cancel₀ hp.ne', mul_one]

end ChainBound

end LogRank.Square.Fast.Brook
