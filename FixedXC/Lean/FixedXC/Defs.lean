module

public import PolygonXC.Basic

/-! Consecutive coordinates of the selected rows have rapidly growing ratios. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FixedXC

def Rapid {n r : ℕ} (Q : ℝ) (A : Fin n → Fin r → ℝ) : Prop :=
  (∀ i j, 0 < A i j) ∧ ∀ i j, i < j → ∀ a b, a < b →
    Q * (A i b * A j a) ≤ A i a * A j b

end FixedXC
