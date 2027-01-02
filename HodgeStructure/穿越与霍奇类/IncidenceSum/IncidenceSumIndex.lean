import IncidenceSumPhase

namespace IncidenceSum

open Finset
open scoped Classical

variable {M : Type*} [AddCommGroup M] {n : ℕ}
variable {A : Fin n → Type*} [∀ i, AddCommGroup (A i)]
variable {put : ∀ i, A i →+ M} {get : ∀ i, M →+ A i}

noncomputable def next (put : ∀ i, A i →+ M) (get : ∀ i, M →+ A i) :
    (∀ i, A i) →+ (∀ i, A i) :=
  AddMonoidHom.id _ - (read get).comp (assemble put)

theorem next_apply (put : ∀ i, A i →+ M) (get : ∀ i, M →+ A i)
    (v : ∀ i, A i) :
    next put get v = v - read get (assemble put v) := rfl

def Starts (v : ∀ i, A i) (k : ℕ) : Prop :=
  ∀ j : Fin n, j.val < k → v j = 0

theorem improves (h : Tests put get) {v : ∀ i, A i} {k : ℕ} (hv : Starts v k) :
    Starts (next put get v) (k+1) := by
  intro j hj
  have hj' : ∀ i, i < j → v i = 0 := by
    intro i hi
    apply hv
    have : i.val < j.val := hi
    omega
  rw [next_apply, Pi.sub_apply, advance h v j hj', sub_self]

end IncidenceSum
