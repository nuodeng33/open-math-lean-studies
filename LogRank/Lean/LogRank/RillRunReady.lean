module

public import LogRank.PrecisionCosts

/-! Expose the exact terminal data and the parameterized protocol input. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine

def energy (n : ℕ) := 64*(n+3)^2
def input (n : ℕ) := 256*(n-1)^4
def output (n : ℕ) := 64*(n+4)^2

def Ready {X Y : Type} [Fintype Y] (n r B : ℕ) (f : X → Y → Bool) : Prop :=
  2^40 ≤ B ∧ r+1 ≤ 2^(B^3) ∧
    ∃ (Z : Type) (_inst : Fintype Z) (d : ℕ) (z : X → Z → ℝ) (P : X → Finset Y),
      d ≤ B ∧ Fintype.card Z ≤ 2^(B^6) ∧
      (∀ x, en (z x) ≤ (B:ℝ)^(energy n)) ∧
      (∀ x, Fintype.card Y ≤ 2^(B^(energy n+38))*(P x).card) ∧
      ∀ x, ∀ y ∈ P x, Represents f z B 10 d x y

abbrev Before (n : ℕ) : Prop :=
  ∃ m, ∀ p s B : ℕ, m ≤ p → Refine.Parameters p s B →
    ∀ r, r+1 ≤ B^(input n*p) →
    ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r → Price (Paths.signed f) (2*√((r:ℝ)+1)) →
        ∃ B', B' ≤ B ∧ Ready n r B' f

end LogRank.RillRun
