import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

namespace Polar
variable {R : Type*} [CommRing R]

/-- Append one last sign equal to the requested product divided by all the previous signs. -/
def oriented (z : R) : List R → R → R
  | [], t => 1 + t * z
  | x::l, t => (1+x) * oriented z l t + (1-x) * oriented z l (-t)

theorem total (z : R) (l : List R) (t : R) :
    oriented z l t = 2^l.length * (1 + t * l.prod * z) := by
  induction l generalizing t with
  | nil => simp [oriented]
  | cons x l ih =>
    rw [oriented, ih, ih, List.prod_cons, List.length_cons, pow_succ]
    ring

theorem isolate (z : R) (l : List R) :
    oriented z l 1 - 2^l.length = 2^l.length * l.prod * z := by
  rw [total]
  ring
end Polar
