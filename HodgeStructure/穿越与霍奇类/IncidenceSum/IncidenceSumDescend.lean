import IncidenceSumNext

namespace IncidenceSum

open Finset
open scoped Classical

variable {M : Type*} [AddCommGroup M] {n : ℕ}
variable {A : Fin n → Type*} [∀ i, AddCommGroup (A i)]
variable {put : ∀ i, A i →+ M} {get : ∀ i, M →+ A i}

theorem onto_read (h : Tests put get) : Function.Surjective (read get) :=
  fun x => ⟨_, reached h x⟩

theorem diverts {J : Type*} [AddCommGroup J] (push : J →+ M)
    (z : M) (v : ∀ i, A i) (a : J) (ha : z = assemble put v + push a)
    (hp : ∀ a, read get (push a) = 0) :
    read get z = read get (assemble put v) := by
  rw [ha, map_add, hp, add_zero]

theorem exact_top {J : Type*} [AddCommGroup J] (h : Tests put get) (push : J →+ M)
    (hp : ∀ a, read get (push a) = 0)
    (span : ∀ z, ∃ v a, z = assemble put v + push a)
    (z : M) : read get z = 0 ↔ ∃ a, push a = z := by
  constructor
  · obtain ⟨v,a,ha⟩ := span z
    intro hz
    rw [diverts push z v a ha hp] at hz
    refine ⟨a, ?_⟩
    rw [ha, detects h hz, map_zero, zero_add]
  · rintro ⟨a,rfl⟩
    exact hp a

end IncidenceSum
