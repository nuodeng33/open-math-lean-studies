import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Prod

namespace ChainFill

abbrev V (R : Type) := R × R × R × R × R × R × R

variable {R : Type} [AddCommGroup R]

def A (x : V R) : V R :=
  (0, x.1, 0, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1)

def v (x : V R) : V R :=
  (x.2.1, x.2.2.2.2.2.2, 0, x.2.1, 0, x.2.2.2.2.2.2, 0)

def b (x : V R) : V R :=
  (-x.2.2.1, x.1 + -x.2.2.2.1, 0, x.2.2.1, x.2.2.2.1, -x.1 + x.2.2.2.2.1, -x.2.1 + x.2.2.2.2.2.1)

def d (x : V R) : V R :=
  (0, 0, x.1, -x.1 + x.2.1, -x.2.1, 0, 0)

def g (x : V R) : V R :=
  (x.2.1 + -x.2.2.2.2.1, -x.2.2.2.2.2.1 + x.2.2.2.2.2.2, -x.1, x.1 + -x.2.2.2.2.1, x.2.1 + -x.2.2.2.2.2.1, 0, 0)

def h (x : V R) : V R :=
  (x.2.2.2.2.2.2, -x.2.2.2.2.2.2, -x.2.1, x.2.1, 0, 0, 0)

def first (x y : V R) : V R := d x + b y

def last (x y : V R) : V R := v x + A y

theorem D_rel (x y : V R) :
    first (A x) (last x y) = A (first x y) := by
  ext <;> simp [first, last, A, v, d, b]
  abel

theorem G_rel (x y : V R) :
    g (last x y) = last (first x y) (g y) + h x := by
  ext <;> simp [first, last, A, v, d, b, g, h] <;> abel

def pair (xy : V R × V R) : V R × V R := (A xy.1, last xy.1 xy.2)

theorem seven (x y : V R) : pair^[7] (x, y) = (0, 0) := by
  ext <;> simp [Function.iterate_succ_apply, pair, last, v, A]

def primary (x : V R) : V R := first (A x) (last x 0)
def secondary (y : V R) : V R := g (last 0 y)

def tracePair (a : R) : R :=
  (primary (a, 0, 0, 0, 0, 0, 0)).1 +
  (primary (0, a, 0, 0, 0, 0, 0)).2.1 +
  (primary (0, 0, a, 0, 0, 0, 0)).2.2.1 +
  (primary (0, 0, 0, a, 0, 0, 0)).2.2.2.1 +
  (primary (0, 0, 0, 0, a, 0, 0)).2.2.2.2.1 +
  (primary (0, 0, 0, 0, 0, a, 0)).2.2.2.2.2.1 +
  (primary (0, 0, 0, 0, 0, 0, a)).2.2.2.2.2.2 +
  (secondary (a, 0, 0, 0, 0, 0, 0)).1 +
  (secondary (0, a, 0, 0, 0, 0, 0)).2.1 +
  (secondary (0, 0, a, 0, 0, 0, 0)).2.2.1 +
  (secondary (0, 0, 0, a, 0, 0, 0)).2.2.2.1 +
  (secondary (0, 0, 0, 0, a, 0, 0)).2.2.2.2.1 +
  (secondary (0, 0, 0, 0, 0, a, 0)).2.2.2.2.2.1 +
  (secondary (0, 0, 0, 0, 0, 0, a)).2.2.2.2.2.2

theorem trace (a : R) : tracePair a = -a := by
  simp [tracePair, primary, secondary, first, last, A, v, b, d, g]

end ChainFill
