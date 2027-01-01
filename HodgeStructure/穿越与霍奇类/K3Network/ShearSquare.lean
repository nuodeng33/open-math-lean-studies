import ShearPath
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Basic

namespace KSShear

variable {U V A : Type} [Semiring A]
variable [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

theorem correction (p : U → Prop) [DecidablePred p] (b : U → V)
    (inj : Function.Injective b) (prev : U → U)
    (disj : ∀ y, p y → ¬p (prev y)) (a d : U → A) :
    (∀ x y, (∑ z : V, fromHop p b prev d x z * intoHop p b a z y) =
      if p y ∧ prev x = y then d y * a y else 0) ∧
    ∀ z z', (∑ y : U, intoHop p b a z' y * fromHop p b prev d y z) = 0 := by
  constructor
  · intro x y
    simp_rw [uniqueTerm p b inj prev a d x y]
    simp
  · intro z z'
    exact Finset.sum_eq_zero fun y _ => noBackTerm p b prev disj a d z z' y

end KSShear