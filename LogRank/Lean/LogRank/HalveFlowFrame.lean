module

public import LogRank.HalveFlowPick
public import LogRank.HalveFlowLoss

/-! The weighted singular frames give an exact one-sided pairing. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.HalveFlow

open Finset Matrix Real Angle Moment
open scoped Classical

variable {H L : Type} [Fintype H] [Fintype L] {A : Matrix H L ℝ} {K m : ℕ}

namespace Pick
variable (S : Pick K A m)

def U : Matrix H (Fin m) ℝ :=
  Matrix.of fun i j => (S.leftFactor j • (A *ᵥ S.W.O.col (S.e j))) i

def V : Matrix L (Fin m) ℝ :=
  Matrix.of fun i j => (S.rightFactor j • S.W.O.col (S.e j)) i

theorem U_col (j : Fin m) :
    S.U.col j = S.leftFactor j • (A *ᵥ S.W.O.col (S.e j)) := rfl

theorem V_col (j : Fin m) :
    S.V.col j = S.rightFactor j • S.W.O.col (S.e j) := rfl

theorem pair : Aᵀ * S.U = S.rho • S.V := by
  ext i j
  change (Aᵀ *ᵥ S.U.col j) i = (S.rho • S.V.col j) i
  rw [U_col,V_col,mulVec_smul,mulVec_mulVec,spectral_col S.W,smul_smul,
    smul_smul,← S.factor_eq]
  rfl

theorem U_norm (j : Fin m) : S.U.col j ⬝ᵥ S.U.col j = (m:ℝ)⁻¹ := by
  rw [U_col,sq_smul,S.left_sq]
  change ((m:ℝ) * S.val j)⁻¹ * test A (S.W.O.col (S.e j)) = _
  rw [col_charge S.W]
  change ((m:ℝ) * S.val j)⁻¹ * S.val j = _
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ (S.vpos j).ne', mul_one]

theorem V_norm (j : Fin m) :
    S.V.col j ⬝ᵥ S.V.col j = S.val j / ((m:ℝ) * S.rho^2) := by
  rw [V_col,sq_smul,spectral_unit,mul_one,S.right_sq]

theorem massU : mass S.U = 1 := by
  rw [col_mass]
  simp only [U_norm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ S.mp.ne']

theorem massV : mass S.V = 1 := by
  rw [col_mass]
  simp only [V_norm]
  rw [← sum_div, S.sum_val, div_self (mul_pos S.mp (sq_pos_of_pos S.rp)).ne']

theorem opU : opLE S.U (2 / √(m:ℝ)) := by
  apply col_op
  · intro i j h
    rw [U_col,U_col,smul_dotProduct,dotProduct_smul,image_dot S.W]
    simp [S.e.injective.ne h]
  intro i
  rw [U_norm,div_pow,sq_sqrt S.mp.le, ← one_div]
  exact div_le_div_of_nonneg_right (by norm_num) S.mp.le

theorem opV : opLE S.V (2 / √(m:ℝ)) := by
  apply col_op
  · intro i j h
    rw [V_col,V_col,smul_dotProduct,dotProduct_smul,spectral_dot]
    simp [S.e.injective.ne h]
  intro i
  rw [V_norm, ← S.right_sq, div_pow,sq_sqrt S.mp.le]
  exact (S.right_cap i).trans_eq (by norm_num)

theorem op (a : ℝ) (ha : √(S.W.d S.u) ≤ a) : opLE A a := by
  intro v
  refine (spectral_ceiling S.W.O S.W.d S.W.left S.W.eq S.max v).trans ?_
  exact mul_le_mul_of_nonneg_right (sqrt_le_iff.mp ha).2 (nn v)

end Pick

end LogRank.HalveFlow
