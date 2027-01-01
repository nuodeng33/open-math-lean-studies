import LiftWitnessPullback
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.Ring.Basic

namespace LiftWitness

/-- Each measurement lies in a torsion-free group.
No finite-dimensionality or enumerability is needed for the family. -/
structure Reading (D G I : Type*) [AddCommGroup D] [AddCommGroup G] where
  step : D →+ D
  test : I → D →+ G
  factor : I → ℕ
  high : ∀ i, 2 < factor i
  reg : ∀ (a : G) (n : ℕ), 0 < n → n • a = 0 → a = 0
  action : ∀ i z, test i (step z) = factor i • test i z
  low : ∀ z, (∀ i, test i z = 0) → step z = (2:ℕ) • z

variable {D G I : Type*} [AddCommGroup D] [AddCommGroup G] (r : Reading D G I)

theorem distinct_scale (a : G) (m n : ℕ) (h : m < n)
    (reg : ∀ v : G, ∀ l : ℕ, 0 < l → l • v = 0 → v = 0)
    (ha : m • a = n • a) : a = 0 := by
  apply reg a (n-m) (Nat.sub_pos_of_lt h)
  rw [sub_nsmul a (Nat.le_of_lt h),ha,add_neg_cancel]

theorem read_low (z : D) :
    r.step z = (2:ℕ) • z ↔ ∀ i, r.test i z = 0 := by
  constructor
  · intro h i
    apply distinct_scale _ _ _ (r.high i) r.reg
    rw [← r.action,h,map_nsmul]
  · exact r.low z

end LiftWitness
