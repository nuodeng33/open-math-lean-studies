import IncidenceSumMeasure

namespace IncidenceSum

open Finset
open scoped Classical

variable {M : Type*} [AddCommGroup M] {n : ℕ}
variable {A : Fin n → Type*} [∀ i, AddCommGroup (A i)]
variable {put : ∀ i, A i →+ M} {get : ∀ i, M →+ A i}

theorem by_surjection {Z : Type*} [AddCommGroup Z] {J : Type*} [AddCommGroup J]
    (h : Tests put get) (sur : Function.Surjective (assemble put))
    (p : Z →+ M) (sp : Function.Surjective p)
    (j : J →+ Z) (ker : ∀ z, p z = 0 ↔ ∃ a, j a = z) :
    Function.Surjective ((read get).comp p) ∧
    ∀ z, read get (p z) = 0 ↔ ∃ a, j a = z := by
  refine ⟨(onto_read h).comp sp, ?_⟩
  intro z
  rw [← ker]
  constructor
  · obtain ⟨v,hv⟩ := sur (p z)
    rw [← hv]
    intro hu
    rw [detects h hu, map_zero]
  · intro hz
    rw [hz, map_zero]

end IncidenceSum
