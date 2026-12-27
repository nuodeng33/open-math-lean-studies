module

public import RankCompetition.NR01.GaleEightRoom

/-! Cyclic support conditions for a projection of dimension at most four. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer

abbrev Label (m : ℕ) := Fin m
abbrev Face (m : ℕ) := Finset (Label m)

variable {m n : ℕ}

theorem Viable.size (h : Viable n m) : 13 ≤ n := by
  unfold Viable at h
  omega

def Spoke (s : Label m → Bool) (t : Label m → ℝ) (U : Face m) :=
  (∃ a b : Label m, a < b ∧ t a = t b ∧ s a ≠ s b ∧ U = {a,b}) ∨
  (∃ a b c : Label m, a < b ∧ b < c ∧ t a < t b ∧ t b < t c ∧
    s a ≠ s b ∧ s b ≠ s c ∧ U = {a,b,c})

def Cut (s : Label m → Bool) (X Y : Face m) :=
  ∃ a b c : Label m, a < b ∧ b < c ∧
    ((s a = s b ∧ s b = s c ∧ X = {a,c} ∧ Y = {b}) ∨
     (s a = s b ∧ s b ≠ s c ∧ X = {b,c} ∧ Y = {a}) ∨
     (s a ≠ s b ∧ s b = s c ∧ X = {a,b} ∧ Y = {c}))

variable [NeZero n]

def change (f : Fin n → Face m) (i : Fin n) := f i ∪ f (i+1)

def Avoids (f : Fin n → Face m) (X Y : Face m) :=
  ∀ i j k l : Fin n, i < j → j < k → k < l →
    X ⊆ change f i → Y ⊆ change f j → X ⊆ change f k → Y ⊆ change f l → False

structure Cycle (s : Label m → Bool) (t : Label m → ℝ) (f : Fin n → Face m) : Prop where
  eligible : ∀ i, Spoke s t (f i)
  inj : Function.Injective f
  outside : ∀ (i k : Fin n), k ≠ i → k ≠ i+1 → ¬ f k ⊆ change f i
  separation : ∀ X Y, Cut s X Y → Avoids f X Y ∧ Avoids f Y X
  singleton : ∀ (i j k l : Fin n) (a : Label m),
    f i \ change f j = {a} → f k \ change f l = {a} →
    slack n i (j+1) * slack n k (l+1) ≤ slack n i (l+1) * slack n k (j+1)

def Evidence (n m : ℕ) [NeZero n] :=
  ∃ (s : Label m → Bool) (t : Label m → ℝ), Monotone t ∧
    ∀ key : Face m → ℕ, ∃ f : Fin n → Face m,
      Cycle s t f ∧ ∀ i, key (f 0) ≤ key (f i)

end RankCompetition.NR01.Gale.Small
