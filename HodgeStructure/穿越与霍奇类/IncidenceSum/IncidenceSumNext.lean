import IncidenceSumUpper

namespace IncidenceSum

open Finset
open scoped Classical

variable {M : Type*} [AddCommGroup M] {n : ℕ}
variable {A : Fin n → Type*} [∀ i, AddCommGroup (A i)]
variable {put : ∀ i, A i →+ M} {get : ∀ i, M →+ A i}

noncomputable def inverse (put : ∀ i, A i →+ M) (get : ∀ i, M →+ A i)
    (z : M) : ∀ i, A i := subtotal put get (read get z) n

theorem left (h : Tests put get) (v : ∀ i, A i) :
    inverse put get (assemble put v) = v :=
  unique h (reached h (read get (assemble put v)))

theorem right (h : Tests put get) (sur : Function.Surjective (assemble put)) (z : M) :
    assemble put (inverse put get z) = z := by
  obtain ⟨v,rfl⟩ := sur z
  rw [left h]

theorem integral (h : Tests put get) (sur : Function.Surjective (assemble put)) :
    Function.Bijective (assemble put) :=
  ⟨(show Function.LeftInverse (inverse put get) (assemble put) from left h).injective, sur⟩

end IncidenceSum
