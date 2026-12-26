module

public import PolygonXC.Frame

/-! The comparison needed for each shared label in the middle intervals. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC

def ComparableRows {n m k : ℕ} (x y s : Fin n → ℝ) (b : Samples n m k) : Prop :=
  ∀ u : Fin (m + 2), ∃ α : Fin k → ℝ, (∀ i, 0 < α i) ∧
    ∀ i j r, (r = b i 2 ⊥ ∨ r = b i 2 ⊤) →
      α i * (y (b i 2 u) - y r - s r * (x (b i 2 u) - x r)) ≤
      α j * (y (b j 2 u) - y r - s r * (x (b j 2 u) - x r))

def PatchBound : Prop :=
  ∀ (n m k : ℕ) (x y s : Fin n → ℝ) (b : Samples n m k),
    Chain x y → Supports x y s → Spread x s b → ComparableRows x y s b →
    Width (fun (u : Fin k × Fin (m + 2)) (l : Lines x y) =>
      lowerSlack x y (b u.1 2 u.2) l) (m + 2 + 12 * k + 12)

end PolygonXC
