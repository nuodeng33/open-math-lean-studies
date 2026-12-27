module

public import LogRank.Basic

/-! Two disjoint nonsingular column minors on the same selected rows. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank

structure TwinMinor {Y : Type} {r : ℕ} (A : Matrix Y (Fin r) ℝ) (k : ℕ) where
  pick : Fin k → Y
  left : Fin k ↪ Fin r
  right : Fin k ↪ Fin r
  disjoint : ∀ i j, left i ≠ right j
  left_inj : Function.Injective (A.submatrix pick left).mulVec
  right_inj : Function.Injective (A.submatrix pick right).mulVec

end LogRank
