import FolioUniform
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Cast
namespace Folio
open Finset
variable {I L : Type*} [DecidableEq I] [DecidableEq L]

theorem den_pos (q : ℚ) : 0 < den q := by
  exact Nat.cast_pos.mpr q.den_pos

omit [DecidableEq I] in
theorem weight_pos (b : I → ℚ) (U : Finset I) : 0 < weight b U :=
  prod_pos (fun _ _ => den_pos _)

theorem step_pos (J : Finset I) (b : I → ℚ) (U : Finset I) :
    0 < step J b U :=
  mul_pos (weight_pos _ _) (inv_pos.mpr (weight_pos _ _))

theorem price_pos (R : Finset L) (J : Finset I) (f : I → L) (b : L → I → ℚ) :
    0 < price R J f b := prod_pos (fun _ _ => step_pos _ _ _)

theorem smallest {x y : ℚ} (pos : 0 < y) (h : Whole (x/y)) (hx : 0 < x) :
    y ≤ x := by
  obtain ⟨k,hk⟩ := h
  have h0 : (0:ℚ) < (k:ℚ) := hk.symm ▸ div_pos hx pos
  have h1 : (1:ℤ) ≤ k := Int.cast_pos.mp h0
  have h2 : (1:ℚ) ≤ x/y := by
    rw [←hk]
    simpa using (Int.cast_le.mpr h1 : ((1:ℤ):ℚ) ≤ (k:ℚ))
  exact (one_le_div pos).mp h2

end Folio
