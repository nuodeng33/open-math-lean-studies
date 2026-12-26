module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Nonnegative row representations. Columns may range over all lower supporting lines. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace PolygonXC

def Width {I J : Type} (M : I → J → ℝ) (r : ℕ) : Prop :=
  ∃ U : I → Fin r → ℝ, (∀ i k, 0 ≤ U i k) ∧
    ∀ j, ∃ c : Fin r → ℝ, (∀ k, 0 ≤ c k) ∧ ∀ i, M i j = ∑ k, U i k * c k

structure Chain {I : Type} [LinearOrder I] (x y : I → ℝ) : Prop where
  mono : StrictMono x
  turn : ∀ i j k, i < j → j < k →
    (y j - y i) * (x k - x j) < (y k - y j) * (x j - x i)

def lineVal {I : Type} (x y : I → ℝ) (i : I) (l : ℝ × ℝ) : ℝ :=
  y i - l.1 * x i + l.2

abbrev Lines {I : Type} (x y : I → ℝ) :=
  {l : ℝ × ℝ // ∀ i, 0 ≤ lineVal x y i l}

def lowerSlack {I : Type} (x y : I → ℝ) (i : I) (l : Lines x y) : ℝ :=
  lineVal x y i l.1

def ChainBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ), Chain x y →
    ∃ r : ℕ, (r : ℝ) ≤ C * Real.sqrt n ∧ Width (lowerSlack x y) r

end PolygonXC
