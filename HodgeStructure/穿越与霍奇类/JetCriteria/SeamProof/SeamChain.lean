import Mathlib.Algebra.Group.Basic
import Mathlib.Data.List.Perm.Basic

namespace Seam

/- A weight is a parity class of a finite list of determinant lines.
Addition records external products. A repeated line cancels by pairing.
All statements about actual algebraic cycles enter as explicit inputs. -/
structure Line where
  G : Type
  [g : AddCommGroup G]
  self : ∀ x : G, x + x = 0

attribute [instance] Line.g

variable {P : Line}

theorem opposite (P : Line) (x y : P.G) (h : x + y = 0) : x = y := by
  exact add_right_cancel (h.trans (P.self y).symm)

theorem common (P : Line) (x y b : P.G) (u : x + b = 0) (v : y + b = 0) :
    x + y = 0 := by
  rw [opposite P x b u, opposite P y b v, P.self]

/-- One replacement in the ordered list. right and left are the two degree-k
sections. h and h' are the auxiliary degree-(k+1) sections. The same body
b appears before the split, the very same hyperplane t after the split. -/
structure Cut (P : Line) (left right : P.G) where
  h : P.G
  h' : P.G
  b : P.G
  t : P.G
  z : P.G
  z' : P.G
  first : h + b = 0
  second : h' + b = 0
  small : z = 0
  small' : z' = 0
  split : h + h' = 0 → left + t + z + h' = 0
  split' : left + t + z + h' = 0 → left + t + z + (right + t + z') = 0

theorem cut_eq {a b : P.G} (c : Cut P a b) : a = b := by
  have h := c.split' (c.split (common P _ _ _ c.first c.second))
  rw [c.small, c.small', add_zero, add_zero] at h
  exact add_right_cancel (opposite P _ _ h)

/-- Same smooth set of ordered equations, with a prescribed anchor. -/
structure Route (r : ℕ) (target : Prop) where
  P : Line
  atStep : ℕ → P.G
  anchor : atStep 0 = 0
  edge : ∀ i, i < r → Cut P (atStep i) (atStep (i+1))
  finish : atStep r = 0 → target

theorem propagated {r : ℕ} {target : Prop} (e : Route r target) :
    ∀ i, i ≤ r → e.atStep i = 0 := by
  intro i
  induction i with
  | zero => exact fun _ => e.anchor
  | succ i ih =>
    intro hi
    exact (cut_eq (e.edge i hi)).symm.trans (ih (by omega))

theorem reach {r : ℕ} {target : Prop} (e : Route r target) : target :=
  e.finish (propagated e r (Nat.le_refl _))

end Seam
