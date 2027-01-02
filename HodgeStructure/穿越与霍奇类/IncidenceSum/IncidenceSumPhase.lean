import IncidenceSumTest

namespace IncidenceSum

open Finset
open scoped Classical

variable {M : Type*} [AddCommGroup M] {n : ℕ}
variable {A : Fin n → Type*} [∀ i, AddCommGroup (A i)]
variable {put : ∀ i, A i →+ M} {get : ∀ i, M →+ A i}

theorem advance (h : Tests put get) (v : ∀ i, A i)
    (j : Fin n) (hv : ∀ i : Fin n, i < j → v i = 0) :
    read get (assemble put v) j = v j := by
  rw [coordinate, sum_eq_single j]
  · exact h.1 j (v j)
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with e | e
    · simp [hv i e]
    · exact h.2 j i e _
  · simp

end IncidenceSum
