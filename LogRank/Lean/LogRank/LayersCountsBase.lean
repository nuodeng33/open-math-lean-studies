module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card

/-! Cumulative binomial coefficients and the corresponding counts in a lower family. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Layers

open Finset

def volume (s d : ℕ) : ℕ := ∑ j ∈ Finset.range (d+1), s.choose j

def mass {t : ℕ} (F : Finset (Finset (Fin t))) (d : ℕ) : ℕ :=
  (F.filter fun a => a.card ≤ d).card

def lower {t : ℕ} (F : Finset (Finset (Fin t))) : Prop :=
  ∀ ⦃a b : Finset (Fin t)⦄, a ∈ F → b ⊆ a → b ∈ F

theorem volume_succ (s d : ℕ) : volume s (d+1) = volume s d + s.choose (d+1) := by
  exact Finset.sum_range_succ _ _

@[simp] theorem volume_zero (s : ℕ) : volume s 0 = 1 := by
  simp [volume]

theorem volume_pos (s d : ℕ) : 0 < volume s d := by
  induction d with
  | zero => simp
  | succ d ih => rw [volume_succ]; omega

end LogRank.Layers
