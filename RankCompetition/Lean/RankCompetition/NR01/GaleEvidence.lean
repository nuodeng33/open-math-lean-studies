module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic

/-!
A finite necessary pattern for a small-dimensional lift.
The order of the nine coordinates is by a weakly increasing slope.
For each ordered triple, only its signs enter the separation tests.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

abbrev Label := Fin 9
abbrev Face := Finset Label

def Spoke (s : Label → Bool) (t : Label → ℝ) (U : Face) :=
  (∃ a b : Label, a < b ∧ t a = t b ∧ s a ≠ s b ∧ U = {a,b}) ∨
  (∃ a b c : Label, a < b ∧ b < c ∧ t a < t b ∧ t b < t c ∧
    s a ≠ s b ∧ s b ≠ s c ∧ U = {a,b,c})

def Cut (s : Label → Bool) (X Y : Face) :=
  ∃ a b c : Label, a < b ∧ b < c ∧
    ((s a = s b ∧ s b = s c ∧ X = {a,c} ∧ Y = {b}) ∨
     (s a = s b ∧ s b ≠ s c ∧ X = {b,c} ∧ Y = {a}) ∨
     (s a ≠ s b ∧ s b = s c ∧ X = {a,b} ∧ Y = {c}))

def change (f : Fin 25 → Face) (i : Fin 24) := f i.castSucc ∪ f i.succ

def Avoids (f : Fin 25 → Face) (X Y : Face) :=
  ∀ i j k l : Fin 24, i < j → j < k → k < l →
    X ⊆ change f i → Y ⊆ change f j → X ⊆ change f k → Y ⊆ change f l → False

structure Report (s : Label → Bool) (t : Label → ℝ) (f : Fin 25 → Face) : Prop where
  eligible : ∀ i, Spoke s t (f i)
  inj : Function.Injective f
  future : ∀ (i : Fin 24) (k : Fin 25), i.succ < k → ¬ f k ⊆ change f i
  separation : ∀ X Y, Cut s X Y → Avoids f X Y ∧ Avoids f Y X

def Evidence :=
  ∃ (s : Label → Bool) (t : Label → ℝ), Monotone t ∧
    ∀ key : Face → ℕ, ∃ f : Fin 25 → Face,
      Report s t f ∧ ∀ i, key (f 0) ≤ key (f i)

end RankCompetition.NR01.Gale
