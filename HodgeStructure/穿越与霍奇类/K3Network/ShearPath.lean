import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fintype.Basic

namespace KSShear

variable {U V A : Type} [Semiring A]
variable [DecidableEq U] [DecidableEq V]

def intoHop (p : U → Prop) [DecidablePred p] (b : U → V)
    (a : U → A) (z : V) (y : U) : A :=
  if p y ∧ z = b y then a y else 0

def fromHop (p : U → Prop) [DecidablePred p] (b : U → V) (prev : U → U)
    (a : U → A) (y : U) (z : V) : A :=
  if p (prev y) ∧ z = b (prev y) then a (prev y) else 0

omit [DecidableEq U] in
theorem noBackTerm (p : U → Prop) [DecidablePred p] (b : U → V)
    (prev : U → U) (disj : ∀ y, p y → ¬p (prev y))
    (a d : U → A) (z z' : V) (y : U) :
    intoHop p b a z' y * fromHop p b prev d y z = 0 := by
  by_cases h : p y
  · simp [fromHop,disj y h]
  · simp [intoHop,h]

theorem uniqueTerm (p : U → Prop) [DecidablePred p] (b : U → V)
    (inj : Function.Injective b) (prev : U → U)
    (a d : U → A) (x y : U) (z : V) :
    fromHop p b prev d x z * intoHop p b a z y =
      if z = b y then (if p y ∧ prev x = y then d y * a y else 0) else 0 := by
  by_cases hz : z = b y
  · subst z
    by_cases e : prev x = y
    · by_cases h : p y <;> simp [intoHop,fromHop,e,h]
    · have ne : b y ≠ b (prev x) := fun v => e (inj v).symm
      simp [fromHop,ne,e]
  · simp [intoHop,hz]

end KSShear