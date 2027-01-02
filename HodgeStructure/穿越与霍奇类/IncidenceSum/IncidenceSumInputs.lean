import IncidenceSumIndex

namespace IncidenceSum

open Finset
open scoped Classical

variable {M : Type*} [AddCommGroup M] {n : ℕ}
variable {A : Fin n → Type*} [∀ i, AddCommGroup (A i)]
variable {put : ∀ i, A i →+ M} {get : ∀ i, M →+ A i}

noncomputable def residual (put : ∀ i, A i →+ M) (get : ∀ i, M →+ A i)
    (x : ∀ i, A i) : ℕ → (∀ i, A i)
  | 0 => x
  | k+1 => next put get (residual put get x k)

theorem prefix_zero (h : Tests put get) (v : ∀ i, A i) (k : ℕ) :
    Starts (residual put get v k) k := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih => exact improves h ih

theorem nil (h : Tests put get) (v : ∀ i, A i) :
    residual put get v n = 0 := by
  funext i
  exact prefix_zero h v n i i.isLt

end IncidenceSum
