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

def SameDirection {I : Type} (f : I → Fin 5 → ℝ) : Prop :=
  (∀ i, Monotone (f i)) ∨ (∀ i, Antitone (f i))

structure Spread {n m k : ℕ} (x s : Fin n → ℝ) (b : Samples n m k) : Prop where
  inside : ∀ i j, StrictMono (b i j)
  between : ∀ i j j', j < j' → ∀ a a', b i j a < b i j' a'
  apart : ∀ i i', i < i' → ∀ j j' a a', b i j a < b i' j' a'
  alongX : SameDirection (extent x b)
  alongS : SameDirection (extent s b)
  alongH : SameDirection (fun i j => extent x b i j * extent s b i j)

def BlockBound : Prop :=
  ∀ (n m k : ℕ) (x y s : Fin n → ℝ) (b : Samples n m k),
    Chain x y → Supports x y s → Spread x s b →
    Width (fun (u : Fin k × Fin (m + 2)) (l : Lines x y) =>
      lowerSlack x y (b u.1 2 u.2) l) (m + 2 + 12 * k + 12)

end PolygonXC
