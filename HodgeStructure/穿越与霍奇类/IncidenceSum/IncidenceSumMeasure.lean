import IncidenceSumGeometric

namespace IncidenceSum

open Finset
open scoped Classical

variable {M : Type*} [AddCommGroup M] {n : ℕ}
variable {A : Fin n → Type*} [∀ i, AddCommGroup (A i)]
variable {put : ∀ i, A i →+ M} {get : ∀ i, M →+ A i}

theorem decomposition {B : AddSubgroup M} (h : Tests put get)
    (hb : ∀ x : M, x ∈ B → read get x = 0)
    (hs : ∀ z : M, ∃ v, z - assemble put v ∈ B) (z : M) :
    z - assemble put (inverse put get z) ∈ B := by
  obtain ⟨v, hv⟩ := hs z
  rw [← correction h z v (hb _ hv)]
  exact hv

theorem quotient_test {B : AddSubgroup M} (h : Tests put get)
    (hb : ∀ x : M, x ∈ B → read get x = 0)
    (hs : ∀ z : M, ∃ v, z - assemble put v ∈ B) (z : M) :
    read get z = 0 ↔ z ∈ B := by
  refine ⟨?_,hb _⟩
  intro hz
  have h0 := decomposition h hb hs z
  have eq : inverse put get z = 0 := detects h ((reached h (read get z)).trans hz)
  rwa [eq, map_zero, sub_zero] at h0

end IncidenceSum
