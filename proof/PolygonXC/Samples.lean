module

public import PolygonXC.Basic

/-! Separated blocks of five groups of samples on a strictly convex chain. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace PolygonXC

def Supports {I : Type} [LinearOrder I] (x y s : I → ℝ) : Prop :=
  StrictMono s ∧ ∀ i j, i ≠ j → 0 < y i - y j - s j * (x i - x j)

abbrev Samples (n m k : ℕ) := Fin k → Fin 5 → Fin (m + 2) → Fin n

def extent {n m k : ℕ} (x : Fin n → ℝ) (b : Samples n m k) (i : Fin k) (j : Fin 5) : ℝ :=
  x (b i j ⊤) - x (b i j ⊥)

end PolygonXC
