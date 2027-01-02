import IncidenceSumSums

namespace IncidenceSum

open Finset
open scoped Classical

variable {M : Type*} [AddCommGroup M] {n : ℕ}
variable {A : Fin n → Type*} [∀ i, AddCommGroup (A i)]
variable {put : ∀ i, A i →+ M} {get : ∀ i, M →+ A i}

theorem stationary {x : ∀ i, A i} (h : read get (assemble put x) = 0) (k : ℕ) :
    residual put get x k = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [residual, ih, next_apply,h,sub_zero]

theorem detects (h : Tests put get) {x : ∀ i, A i}
    (hz : read get (assemble put x) = 0) : x = 0 :=
  (stationary hz n).symm.trans (nil h x)

theorem unique (h : Tests put get) {x y : ∀ i, A i}
    (he : read get (assemble put x) = read get (assemble put y)) : x = y := by
  apply sub_eq_zero.mp
  apply detects h
  rw [map_sub, map_sub, he, sub_self]

end IncidenceSum
