import RowParityBound

namespace RowParity

open Finset
open scoped Classical

variable {κ : Type*}

noncomputable def flipAt (j : κ) (x : κ → Bool) := Function.update x j (!x j)

theorem twice_flip (j : κ) (x : κ → Bool) : flipAt j (flipAt j x) = x := by
  simp [flipAt,Function.update_idem]

theorem flipped (j : κ) (x : κ → Bool) : flipAt j x ≠ x := by
  intro e
  have a := congrFun e j
  rw [flipAt, Function.update_self] at a
  exact Bool.not_ne_self _ a

theorem keep_far {i j : κ} (h : i ≠ j) (x : κ → Bool) : flipAt j x i = x i :=
  Function.update_of_ne h _ _

end RowParity
