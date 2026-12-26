module

public import TensorFrontiers.TR19.Hopf.Mixed
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A product-of-spheres obstruction with independent sign characters on
any finite number of factors. The coefficient is computed modulo two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf.Many

open Borsuk

variable {k : ℕ}

abbrev Exps (k : ℕ) := Fin k → ℕ
abbrev Rule (k : ℕ) := Fin k → Bool
abbrev Inputs (n : Fin k → ℕ) := ∀ i, Point (n i)

def lower (e : Exps k) (i : Fin k) : Exps k :=
  fun j => if j = i then e j - 1 else e j

def coeff : List (Rule k) → Exps k → Bit
  | [], e => if ∀ i, e i = 0 then 1 else 0
  | r :: rs, e => ∑ i, if r i = true ∧ 0 < e i then coeff rs (lower e i) else 0

def flip {n : Fin k → ℕ} (i : Fin k) (x : Inputs n) : Inputs n :=
  fun j => if j = i then -x j else x j

/-- Target form of the parity test, with no geometric regularity needed
beyond continuity and the separate sign rules. -/
def ZeroProperty (k : ℕ) : Prop :=
  ∀ {n : Fin k → ℕ} {p : ℕ}, (∀ i, 0 < n i) →
    ∀ (χ : Fin p → Rule k), p = ∑ i, (n i - 1) →
    coeff (List.ofFn χ) (fun i => n i - 1) = 1 →
    ∀ (f : Inputs n → Point p), Continuous f →
      (∀ i x t, f (flip i x) t = if χ t i then -f x t else f x t) →
      ∃ x, (∀ i, x i ≠ 0) ∧ f x = 0

end TensorFrontiers.TR19.Hopf.Many
