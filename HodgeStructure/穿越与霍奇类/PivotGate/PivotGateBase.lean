import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

namespace PivotGate

variable {R : Type*} [Ring R] {e q a b : R}

def error (e b q a : R) := e - e*b*q*a*e

def series (z : R) (n : ℕ) := ∑ i ∈ Finset.range n, z^i

theorem vanishing_sum {z : R} {n : ℕ} (h : z^n = 0) :
    (1-z) * series z n = 1 := by
  unfold series
  rw [← neg_sub,neg_mul,mul_geom_sum,h,zero_sub,neg_neg]

theorem fixed_error (he : e*e=e) : e * error e b q a = error e b q a := by
  unfold error
  rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,he]

theorem expel (he : e*e=e) : e * (1-error e b q a) = e*b*q*a*e := by
  rw [mul_sub,mul_one,fixed_error he]
  exact sub_sub_cancel _ _

end PivotGate
