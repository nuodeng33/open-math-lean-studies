import IncidenceSumInputs

namespace IncidenceSum

open Finset
open scoped Classical

variable {M : Type*} [AddCommGroup M] {n : ℕ}
variable {A : Fin n → Type*} [∀ i, AddCommGroup (A i)]
variable {put : ∀ i, A i →+ M} {get : ∀ i, M →+ A i}

noncomputable def subtotal (put : ∀ i, A i →+ M) (get : ∀ i, M →+ A i)
    (x : ∀ i, A i) : ℕ → (∀ i, A i)
  | 0 => 0
  | k+1 => subtotal put get x k + residual put get x k

theorem telescopes (put : ∀ i, A i →+ M) (get : ∀ i, M →+ A i)
    (x : ∀ i, A i) (k : ℕ) :
    read get (assemble put (subtotal put get x k)) + residual put get x k = x := by
  induction k with
  | zero => simp [residual,subtotal]
  | succ k ih =>
    rw [subtotal, residual, next_apply, map_add, map_add, add_assoc,
      add_sub_cancel, ih]

theorem reached (h : Tests put get) (x : ∀ i, A i) :
    read get (assemble put (subtotal put get x n)) = x := by
  simpa only [nil h x, add_zero] using telescopes put get x n

end IncidenceSum
