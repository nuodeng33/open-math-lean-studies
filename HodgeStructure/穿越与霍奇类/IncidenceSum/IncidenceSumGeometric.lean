import IncidenceSumDescend

namespace IncidenceSum

open Finset
open scoped Classical

variable {M : Type*} [AddCommGroup M] {n : ℕ}
variable {A : Fin n → Type*} [∀ i, AddCommGroup (A i)]
variable {put : ∀ i, A i →+ M} {get : ∀ i, M →+ A i}

theorem subtract_input (h : Tests put get) (x : M) :
    read get (x - assemble put (inverse put get x)) = 0 := by
  rw [map_sub]
  exact sub_eq_zero.mpr (reached h (read get x)).symm

theorem correction (h : Tests put get) (x : M) (v : ∀ i, A i)
    (hv : read get (x - assemble put v) = 0) : v = inverse put get x := by
  rw [map_sub, sub_eq_zero] at hv
  apply unique h
  exact hv.symm.trans (reached h (read get x)).symm

theorem unchanged (put : ∀ i, A i →+ M) {x y : M} (e : read get x = read get y) :
    inverse put get x = inverse put get y := by
  unfold inverse
  rw [e]

end IncidenceSum
