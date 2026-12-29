module

public import LogRank.SlotMoveFactors

/-! Trace duality after compressing on both sides, and a bound for perturbing a Gram matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotFidelity

open Finset Matrix Angle Real
variable {X Y Z I J : Type} [Fintype X] [Fintype Y] [Fintype I]

theorem trace_compress (A : Matrix X Y ℝ) {L : Matrix I X ℝ} {R : Matrix Y I ℝ}
    (hl : PolarTest Lᵀ) (hr : PolarTest Rᵀ) :
    (L * A * R).trace ≤ nuclear A := by
  have ht : PolarTest (Lᵀ * Rᵀ) := by
    intro K _ M
    rw [← Matrix.mul_assoc]
    exact (hr _).trans (hl _)
  have hh := ht.bound A
  rwa [transpose_mul, transpose_transpose, transpose_transpose, ← Matrix.mul_assoc,
    trace_mul_comm, ← Matrix.mul_assoc] at hh

theorem nuclear_gr_diff (U Z : Matrix X I ℝ) (hu : mass U = 1) :
    nuclear (Uᵀ * U - Zᵀ * Z) ≤ 2 * √(mass (U-Z)) + mass (U-Z) := by
  let W := U - Z
  have hw : mass W = mass (U-Z) := rfl
  have hn : mass (-W) = mass W := by simp [mass_sum]
  have h₁ : nuclear (Uᵀ * W) ≤ √(mass W) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (mass_nn _)]
    simpa only [mass_trans, hu, one_mul] using nuclear_charge Uᵀ W
  have h₂ : nuclear (Wᵀ * U) ≤ √(mass W) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (mass_nn _)]
    simpa only [mass_trans, hu, mul_one] using nuclear_charge Wᵀ U
  have h₃ : nuclear (Wᵀ * (-W)) ≤ mass W := by
    apply le_of_sq_le_sq _ (mass_nn _)
    simpa only [mass_trans, hn, sq] using nuclear_charge Wᵀ (-W)
  have he : Uᵀ * U - Zᵀ * Z = Uᵀ * W + Wᵀ * U + Wᵀ * (-W) := by
    unfold W
    rw [transpose_sub, Matrix.mul_neg, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub]
    abel
  rw [he, ← hw]
  apply (nuclear_add _ _).trans
  exact (add_le_add ((nuclear_add _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring)

end LogRank.SlotFidelity
