import LegendreGridShift
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace LegendreGrid
open Matrix

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
def pos (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun i := (i.val : ZMod p)
  invFun i := ⟨i.val, i.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv i := ZMod.natCast_zmod_val i

omit [Fact p.Prime] in
theorem pos_val [NeZero p] (i : Fin p) : (pos p i).val = i.val :=
  ZMod.val_natCast_of_lt i.isLt

noncomputable def basischange (y z : ZMod p → ℤ) : Matrix (ZMod p) (ZMod p) ℤ :=
  of fun i j => if j.val = 0 then y i else if j.val = 1 then z i
                else mate (ZMod p) i ((j.val - 2 : ℕ) : ZMod p)

noncomputable def short (y z : ZMod p → ℤ) : Matrix (Fin p) (Fin p) ℤ :=
  (first (ZMod p) * basischange y z).submatrix (pos p) (pos p)

theorem short_col (y z : ZMod p → ℤ) (i j : Fin p) :
    short y z i j =
      (first (ZMod p) *ᵥ
       (if j.val = 0 then y else if j.val = 1 then z
        else (mate (ZMod p)).col ((j.val - 2 : ℕ) : ZMod p))) (pos p i) := by
  change (first (ZMod p) * basischange y z).col (pos p j) (pos p i) = _
  rw [col_mul_eq_mulVec_col]
  have hc : (basischange y z).col (pos p j) =
      if j.val = 0 then y else if j.val = 1 then z else
        (mate (ZMod p)).col ((j.val - 2 : ℕ) : ZMod p) := by
    ext k
    simp only [basischange, Matrix.col_apply, of_apply, pos_val]
    split_ifs <;> rfl
  rw [hc]

end LegendreGrid
