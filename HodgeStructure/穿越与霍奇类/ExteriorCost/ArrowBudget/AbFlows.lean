import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ArrowBudget
abbrev Step := ℚ × ℚ
abbrev Table := List Step

def degree (s : Step) : ℤ := if s.1 < s.2 then 1 else -1
def flow (u : ℚ → ℤ) (s : Step) : ℤ := u s.2 - u s.1
def valid (s : Step) : Prop := 0 < s.1 ∧ s.1 < 1 ∧ 0 < s.2 ∧ s.2 < 1 ∧ s.1 ≠ s.2

def mass (L : Table) (f : Step → ℤ) : ℤ := (L.map f).sum

@[simp] theorem mass_cons (s : Step) (L : Table) (f : Step → ℤ) :
    mass (s :: L) f = f s + mass L f := by simp [mass]

@[simp] theorem mass_zero (f : Step → ℤ) : mass [] f = 0 := rfl

@[simp] theorem mass_add (L M : Table) (f : Step → ℤ) :
    mass (L ++ M) f = mass L f + mass M f := by simp [mass]

@[simp] theorem mass_repeat (k : ℕ) (s : Step) (f : Step → ℤ) :
    mass (List.replicate k s) f = k * f s := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, mass_cons, ih]; push_cast; ring

end ArrowBudget
