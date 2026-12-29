import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Matrix
namespace LineCost

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem dropFirst {A : Matrix Unit Unit ℝ} {B : Matrix Unit ι ℝ} {D : Matrix ι ι ℝ}
    (h : (fromBlocks A B Bᴴ D).PosDef) :
    (D - Bᴴ * A⁻¹ * B).PosDef ∧
    (∀ i, (D - Bᴴ * A⁻¹ * B) i i ≤ D i i) ∧
    det (fromBlocks A B Bᴴ D) = A () () * det (D - Bᴴ * A⁻¹ * B) := by
  have ha : A.PosDef := h.submatrix (e := Sum.inl) Sum.inl_injective
  let _ := ha.isUnit.invertible
  have hh := (ha.fromBlocks₁₁ B D).mp h.posSemidef
  have he : det (fromBlocks A B Bᴴ D) = A () () * det (D - Bᴴ * A⁻¹ * B) := by
    rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,Matrix.det_unique]
  refine ⟨?_,?_,he⟩
  · rw [hh.posDef_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    have hn := h.det_pos.ne'
    rw [he] at hn
    exact right_ne_zero_of_mul hn
  intro i
  rw [Matrix.sub_apply]
  apply sub_le_self
  have hp : 0 < A () () := ha.diag_pos
  simp [Matrix.mul_apply,Matrix.inv_subsingleton,Ring.inverse_eq_inv]
  nlinarith [mul_nonneg (inv_nonneg.mpr hp.le) (sq_nonneg (B () i))]

end LineCost
