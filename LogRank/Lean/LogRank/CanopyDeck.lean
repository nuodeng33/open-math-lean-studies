module

public import LogRank.CanopyRate
public import LogRank.CanopySplit

/-! Finite products of selected vectors with an arbitrary vector in the last factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


variable {k n d e g p q m : ℕ}

def Deck (H J : Type) : ℕ → Type
  | 0 => J
  | m+1 => H × Deck H J m

instance instDeck (H J : Type) [Fintype H] [Fintype J] (m : ℕ) : Fintype (Deck H J m) := by
  induction m with
  | zero => exact ‹Fintype J›
  | succ m ih =>
    change Fintype (H × Deck H J m)
    exact inferInstance

def branch (x : X → H → ℝ) (i : ℕ → X) (v : J → ℝ) :
    (m : ℕ) → Deck H J m → ℝ
  | 0 => v
  | m+1 => tens (x (i m)) (branch x i v m)

def Uses (V : Finset X) (m : ℕ) (i : ℕ → X) := ∀ l < m, i l ∈ V

theorem Uses.prev {i : ℕ → X} (hi : Uses V (m+1) i) (h : V ⊆ U) : Uses U m i :=
  fun _ h' => h (hi _ (Nat.lt_succ_of_lt h'))

def Safe (K n : ℕ) (x : X → H → ℝ) (V : Finset X)
    (Q : Matrix Z (Deck H J m) ℝ) : Prop :=
  ∀ i : ℕ → X, Uses V m i → ∀ v : J → ℝ, en v ≤ 1 →
    (test Q (branch x i v m))^n ≤ Angle.mass Q * rate ((K:ℝ)^2400) n ^ m

end LogRank.Canopy
