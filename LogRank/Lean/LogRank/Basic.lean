module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.Log

/-! Total Boolean communication matrices and monochromatic rectangle covers. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank

variable {X Y : Type}

def bitMatrix (f : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => if f x y then (1 : ℝ) else 0

@[simp] theorem bitMatrix_apply (f : X → Y → Bool) (x : X) (y : Y) :
    bitMatrix f x y = if f x y then 1 else 0 := rfl

/-- No disjointness is imposed on these rectangles. Empty rectangles are allowed. -/
def Covers (f : X → Y → Bool) (b : Bool) (k : ℕ) : Prop :=
  ∃ (A : Fin k → Set X) (B : Fin k → Set Y),
    ∀ x y, f x y = b ↔ ∃ i, x ∈ A i ∧ y ∈ B i

end LogRank
