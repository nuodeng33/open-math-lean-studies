module

public import LogRank.JetDampRows

/-! Scaling by the actual input length makes the cut and its adjoint contractions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
open scoped Classical
variable {Z : Type} [Fintype Z] {d : ℕ}

theorem cut_damp_apply (c : ℝ) (p : Key Z d × Key Z d) (w : Key Z d) :
    (cut Z d * damp Z d c) p w = cut Z d p w * (c^w.val.length)⁻¹ := by
  rw [damp,mul_diagonal]

theorem cut_damp_pair (c : ℝ) (p : Key Z d × Key Z d) (w : Key Z d) :
    (cut Z d * damp Z d c) p w =
      cut Z d p w * (c^(p.1.val.length+p.2.val.length))⁻¹ := by
  rw [cut_damp_apply]
  by_cases h : p.1.val.length+p.2.val.length = w.val.length
  · rw [h]
  have hz : cut Z d p w = 0 := cut_length _ _ _ h
  rw [hz,zero_mul,zero_mul]

theorem cut_damp_row (p : Key Z d × Key Z d) :
    ∑ w, (cut Z d * damp Z d 2) p w ≤ 1 := by
  simp only [cut_damp_pair,← Finset.sum_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  exact cut_row_lengths p

theorem cut_damp_col (w : Key Z d) :
    ∑ p, (cut Z d * damp Z d 2) p w = 1 := by
  simp only [cut_damp_apply,← Finset.sum_mul,cut_col]
  exact mul_inv_cancel₀ (by positivity)

theorem cut_damp_contractive (Z : Type) [Fintype Z] (d : ℕ) :
    Contractive (cut Z d * damp Z d 2) := by
  intro v
  have hp (p : Key Z d × Key Z d) (w : Key Z d) : 0 ≤ (cut Z d * damp Z d 2) p w := by
    rw [cut_damp_apply]
    exact mul_nonneg (cut_nonneg _ _) (by positivity)
  simpa only [one_mul] using schur_test hp cut_damp_row (fun w => (cut_damp_col w).le)
    zero_le_one v

theorem damp_cut_contractive (Z : Type) [Fintype Z] (d : ℕ) :
    Contractive (damp Z d 2 * (cut Z d)ᵀ) := by
  simpa only [transpose_mul,damp_symm] using (cut_damp_contractive Z d).trans

end LogRank.Jet
