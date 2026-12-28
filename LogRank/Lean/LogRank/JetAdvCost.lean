module

public import LogRank.JetAdvLift

/-! Coordinate changes, contraction of the tensor product, and the price of the split. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {H I L K : Type} [Fintype H] [Fintype I] [Fintype L] [Fintype K]

theorem adv_mass_left {A : Matrix H I ℝ} (ha : Contractive A) (D : Matrix I L ℝ) :
    Angle.mass (A * D) ≤ Angle.mass D := by
  rw [Compression.mass_after,Compression.mass_cols]
  exact sum_le_sum fun i _ => ha (D.col i)

theorem adv_mass_right {A : Matrix H I ℝ} (ha : Contractive A) (D : Matrix L H ℝ) :
    Angle.mass (D * A) ≤ Angle.mass D := by
  rw [← Angle.mass_trans,transpose_mul,← Angle.mass_trans D]
  exact adv_mass_left ha.trans _

theorem adv_contract_kron {A : Matrix H I ℝ} {C : Matrix K L ℝ}
    (ha : Contractive A) (hc : Contractive C) : Contractive (kronecker A C) := by
  intro v
  change Compression.en (kronecker A C *ᵥ v) ≤ Compression.en v
  have he : Compression.plane (kronecker A C *ᵥ v) =
      ((Compression.plane v * Cᵀ)ᵀ * Aᵀ)ᵀ := Compression.test_plane Aᵀ Cᵀ v
  rw [← Compression.plane_cost,← Compression.plane_cost v,he,Angle.mass_trans]
  apply (adv_mass_right ha.trans _).trans
  rw [Angle.mass_trans]
  exact adv_mass_right hc.trans _

theorem adv_mass_smul (M : Matrix H I ℝ) (c : ℝ) :
    Angle.mass (c • M) = c^2 * Angle.mass M := by
  simp only [Angle.mass_sum,Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem adv_cancel (d : ℕ) : (((2:ℝ)^d)⁻¹)^2 * 4^d = 1 := by
  rw [inv_pow,← pow_mul,mul_comm d 2,pow_mul,show (2:ℝ)^2 = 4 by norm_num,
    inv_mul_cancel₀ (by positivity)]

theorem adv_normalize {a b : ℝ} (h : a ≤ 4^d * b) : (((2:ℝ)^d)⁻¹)^2 * a ≤ b := by
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg (((2:ℝ)^d)⁻¹))).trans_eq
  rw [← mul_assoc,adv_cancel,one_mul]

end LogRank.Jet
