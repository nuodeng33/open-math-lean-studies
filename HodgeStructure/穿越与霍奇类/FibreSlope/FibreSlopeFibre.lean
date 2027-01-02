import FibreSlopeGraph

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}

theorem no_extra [FiniteDimensional ℚ W] [FiniteDimensional ℚ V]
    (hr : Function.Injective r) {s : ℚ} (h : ∀ x ∈ A, Solves Q r s x)
    (t : ℚ) {x : V} (hx : Solves Q r t x) : x ∈ A := by
  have hi : A ≤ LinearMap.range (tilt Q r s) := h
  have he := whole (Q := Q) (s := s) hr hi (fun _ h' => h')
  obtain ⟨z, rfl⟩ := hx
  rw [inside Q r t, ← inside Q r s]
  exact he.symm.le (LinearMap.mem_range_self _ _)

end FibreSlope
