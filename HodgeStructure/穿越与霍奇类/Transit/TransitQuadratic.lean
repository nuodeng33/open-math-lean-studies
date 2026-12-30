import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Transit

structure Form (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] where
  q : V → R
  b : V → V → R
  sum : ∀ x y : V, q (x+y) = q x + b x y + q y
  hom : ∀ a : R, ∀ x : V, q (a • x)=a^2*q x
  sym : ∀ x y, b x y=b y x
  add : ∀ x y z, b (x+y) z=b x z+b y z
  mul : ∀ a : R, ∀ x y, b (a • x) y=a*b x y

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable (Q : Form R V)

theorem b_add (x y z : V) : Q.b x (y+z)=Q.b x y+Q.b x z := by
  rw [Q.sym,Q.add,Q.sym y,Q.sym z]

theorem b_mul (a : R) (x y : V) : Q.b x (a • y)=a*Q.b x y := by
  rw [Q.sym,Q.mul,Q.sym y]

theorem diagonal (x : V) : Q.b x x=2*Q.q x := by
  have h := Q.hom 2 x
  rw [two_smul,Q.sum] at h
  linear_combination h

theorem pencil (x y : V) (a : R) :
    Q.q (x + a • y) = Q.q x + a * Q.b x y + a^2 * Q.q y := by
  rw [Q.sum,b_mul,Q.hom]

end Transit
