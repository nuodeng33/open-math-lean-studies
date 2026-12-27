module

public import PolygonXC.Basic

/-! Uniform sublinear width for a fixed inner dimension. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FixedXC

/-- A fixed number of coordinates suffices to describe all columns by possibly
signed linear combinations. At sufficiently many rows their nonnegative width
is at most any specified positive fraction of the row count. -/
def Economy (r : ℕ) : Prop :=
  ∀ s : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (J : Type) (P : Fin n → Fin r → ℝ) (M : Fin n → J → ℝ),
      (∀ i j, 0 ≤ M i j) →
      (∀ j, ∃ c : Fin r → ℝ, ∀ i, M i j = ∑ a, P i a * c a) →
      ∃ m : ℕ, s * m ≤ n ∧ PolygonXC.Width M m

end FixedXC
