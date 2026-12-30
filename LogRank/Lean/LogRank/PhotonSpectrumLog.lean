module

public import LogRank.PhotonSpectrumBase

/-! A single sum of scalar log likelihoods expresses the spectral cross entropy. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Finset Matrix Real StatePick BinaryGrowth
open scoped Classical

variable {I : Type} [Fintype I] {A B : Matrix I I ℝ}
variable (V : View A) (W : View B)

theorem trace_basis (H : Matrix I I ℝ) :
    (A * H).trace = ∑ i, V.d i * (V.Oᵀ * H * V.O) i i := by
  calc
    _ = (diagonal V.d * (V.Oᵀ * H * V.O)).trace := by
      conv => lhs; rw [V.eq, rebuild, Matrix.mul_assoc V.O, Matrix.mul_assoc V.O,
        trace_mul_comm V.O]
      simp only [Matrix.mul_assoc]
    _ = _ := by simp only [trace, diag_apply, diagonal_mul]

theorem trace_image (g : I → ℝ) :
    (A * rebuild W.O g).trace = ∑ z, lhs V W z * g z.2 := by
  rw [trace_basis V, Fintype.sum_prod_type]
  have hx : V.Oᵀ * rebuild W.O g * V.O =
      changeBasis V W * diagonal g * (changeBasis V W)ᵀ := by
    rw [change_transpose]
    simp only [rebuild, changeBasis, Matrix.mul_assoc]
  rw [hx]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_diagonal, transpose_apply]
  simp only [lhs]
  ring

theorem tangent : (B * logOp W).trace = W.val := by
  conv => lhs; arg 1; arg 1; rw [W.eq]
  rw [logOp, Angle.build_prod W.right, rebuild, trace_mul_comm, ← Matrix.mul_assoc,
    W.right, Matrix.one_mul, trace_diagonal]
  rfl

private theorem log_entry (z : I × I) (h : 0 < lhs V W z → 0 < rhs V W z) :
    lhs V W z * log (lhs V W z / rhs V W z) =
      lhs V W z * log (V.d z.1) - lhs V W z * log (W.d z.2) := by
  rcases (lhs_nn V W z).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul, zero_mul, sub_zero]
  have hq := h hp
  have hc := pos_of_mul_pos_right hp (V.nn z.1)
  have ha := pos_of_mul_pos_left hp (sq_nonneg _)
  have hb := pos_of_mul_pos_left hq (sq_nonneg _)
  unfold lhs rhs
  rw [mul_div_mul_right _ _ hc.ne', log_div ha.ne' hb.ne', mul_sub]

theorem cross_log_of_support (h : ∀ z, 0 < lhs V W z → 0 < rhs V W z) :
    (∑ z, lhs V W z * log (lhs V W z / rhs V W z)) =
      V.val - (A * logOp W).trace := by
  have hh : (∑ z, lhs V W z * log (V.d z.1)) = V.val := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_mul, lhs_total, View.val]
  simp_rw [fun z => log_entry V W z (h z)]
  rw [sum_sub_distrib, hh, logOp, trace_image V W]

theorem cross_log (h : ∃ c : ℝ, (c • B - A).PosSemidef) :
    (∑ z, lhs V W z * log (lhs V W z / rhs V W z)) =
      V.val - (A * logOp W).trace :=
  cross_log_of_support V W (support V W h)

end LogRank.Photon
