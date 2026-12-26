module

public import RA18.SparseIndexPrices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The exact four diagonal moments of a single joint certificate. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Index.Prices
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} {Q : Chart ι r}
    {u : Fin r → ℝ} (P : Prices Q u)

theorem TX_eq (j : Q.J) :
    (Q.Tᵀ * P.X) j = Real.sqrt (1-Q.e j) •
      (fun S => Real.sqrt (P.p S)*P.val j.val S) := by
  funext S
  change (∑ i, Q.Tᵀ j i * (Real.sqrt (P.p S)*P.z S i)) =
    Real.sqrt (1-Q.e j) * (Real.sqrt (P.p S)*(Q.A *ᵥ P.z S) j.val)
  rw [mul_left_comm (Real.sqrt (1-Q.e j)),← Q.outside_eval]
  simp only [mulVec,dotProduct,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem TB_eq (i : Fin r) :
    (Q.T * P.B) i = -(Real.sqrt (Q.d i))⁻¹ •
      (fun S => Real.sqrt (P.p S)*P.dev (Q.lead i) S) := by
  funext S
  change (∑ j, Q.T i j * (Real.sqrt (P.p S)*Q.tail S (P.z S) j)) =
    -(Real.sqrt (Q.d i))⁻¹ * (Real.sqrt (P.p S)*P.dev (Q.lead i) S)
  calc
    _ = Real.sqrt (P.p S) * (Q.T *ᵥ Q.tail S (P.z S)) i := by
      rw [mulVec,dotProduct,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [Q.tail_read S (P.h S).null]; unfold dev val;ring

theorem X_sq (i : Fin r) : sq (P.X i) = Q.d i := by
  rw [P.X_eq,euclid_smul,Real.sq_sqrt (Q.d_pos i).le,P.valuated,mul_one]

theorem B_sq (j : Q.J) : sq (P.B j) = Q.e j := by
  have hp := sub_pos.mpr (Q.e_lt j)
  rw [P.B_eq,euclid_smul,inv_pow,Real.sq_sqrt hp.le,P.weighted]
  change (1-Q.e j)⁻¹ * (Q.e j * (1-Q.e j)) = _
  field_simp

theorem TX_sq (j : Q.J) : sq ((Q.Tᵀ * P.X) j) = 1-Q.e j := by
  rw [P.TX_eq,euclid_smul,Real.sq_sqrt (sub_pos.mpr (Q.e_lt j)).le,P.valuated,mul_one]

theorem TB_sq (i : Fin r) : sq ((Q.T * P.B) i) = 1-Q.d i := by
  have hp := Q.d_pos i
  rw [P.TB_eq,euclid_smul,neg_sq,inv_pow,Real.sq_sqrt hp.le,P.weighted]
  change (Q.d i)⁻¹ * (Q.d i * (1-Q.d i)) = _
  field_simp

theorem X_orthogonal_TB (i k : Fin r) : P.X i ⬝ᵥ (Q.T * P.B) k = 0 := by
  change P.X i ⬝ᵥ (Q.T k ᵥ* P.B) = 0
  rw [dotProduct_comm,← dotProduct_mulVec]
  have he : P.B *ᵥ P.X i = 0 := by
    funext j
    exact (dotProduct_comm _ _).trans (P.X_orthogonal_B i j)
  rw [he,dotProduct_zero]

theorem X_orthogonal_top (i : Fin r) (v : Q.J → ℝ) :
    P.X i ⬝ᵥ (P.Bᵀ *ᵥ v) = 0 := by
  rw [dotProduct_mulVec,vecMul_transpose]
  have he : P.B *ᵥ P.X i = 0 := by
    funext j
    exact (dotProduct_comm _ _).trans (P.X_orthogonal_B i j)
  rw [he,zero_dotProduct]

end RA18.Weight.Index.Prices
