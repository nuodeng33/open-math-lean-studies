module

public import LogRank.HalveFlowSpectral

/-! Trace comparison for arbitrary positive integer powers, and the rectangular switch. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.HalveFlow

open Finset Matrix Real Angle Moment
open scoped Classical

open BinaryGrowth StatePick
variable {H L : Type} [Fintype H] [Fintype L] {A : Matrix H L ℝ}

theorem mixed_power {X Y : Matrix L L ℝ} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hle : ∀ v, v ⬝ᵥ Y *ᵥ v ≤ v ⬝ᵥ X *ᵥ v) (n : ℕ) :
    (Y^(n+1)).trace ≤ (X^n * Y).trace := by
  let V := see hy
  rw [trace_power V]
  conv => rhs; arg 1; arg 2; rw [V.eq]
  rw [trace_build]
  refine sum_le_sum fun i _ => ?_
  have h := hle (V.O.col i)
  rw [spectral_col V, dotProduct_smul, smul_eq_mul, spectral_unit, mul_one] at h
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (V.nn i) h n).trans
      (ray_power (see hx) _ (spectral_unit V i) n)) (V.nn i)

theorem rect_power (A : Matrix H L ℝ) (n : ℕ) :
    (A * Aᵀ)^n * A = A * (Aᵀ * A)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Matrix.one_mul,Matrix.mul_one]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ A,
      ih, Matrix.mul_assoc, ← pow_succ]

theorem pot_swap (A : Matrix H L ℝ) {K : ℕ} (hk : 0 < K) :
    pot K Aᵀ = pot K A := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pot, transpose_transpose, pow_succ, ← Matrix.mul_assoc, rect_power, trace_mul_comm,
    ← Matrix.mul_assoc, ← pow_succ', pot]

theorem rect_loss {T : Matrix H H ℝ} (ht : Contractive T) (A : Matrix H L ℝ) (n : ℕ) :
    pot (n+1) (T * A) ≤ ((Aᵀ * A)^n * ((T * A)ᵀ * (T * A))).trace := by
  apply mixed_power (gram_psd A) (gram_psd (T * A))
  intro v
  rw [← test_cov, ← test_cov, test, ← mulVec_mulVec]
  exact ht _

theorem trace_swap_gram (M : Matrix H L ℝ) (D : Matrix H H ℝ) (n : ℕ) :
    ((Mᵀ * M)^n * (Mᵀ * D * M)).trace = (D * (M * Mᵀ)^(n+1)).trace := by
  rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← rect_power,
     ← Matrix.mul_assoc, Matrix.mul_assoc _ M Mᵀ, ← pow_succ, trace_mul_comm]

theorem rect_loss_left {T : Matrix H H ℝ} (ht : Contractive T) (A : Matrix H L ℝ)
    (n : ℕ) :
    pot (n+1) (T * A) ≤ ((Tᵀ * T) * (A * Aᵀ)^(n+1)).trace := by
  have h := rect_loss ht A n
  rw [transpose_mul, ← Matrix.mul_assoc (Aᵀ * Tᵀ), Matrix.mul_assoc Aᵀ Tᵀ, trace_swap_gram] at h
  exact h

end LogRank.HalveFlow
