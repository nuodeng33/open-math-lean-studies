import FibreSlopeFibre

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}

theorem same_range [FiniteDimensional ℚ W] [FiniteDimensional ℚ V]
    (hr : Function.Injective r) {s : ℚ} (h : ∀ x ∈ A, Solves Q r s x)
    {t : ℚ} (ht : Function.Injective (tilt Q r t)) :
    LinearMap.range (tilt Q r t) = A := by
  refine Submodule.eq_of_le_of_finrank_le (fun _ h' => no_extra hr h t h') ?_
  rw [LinearMap.finrank_range_of_inj ht]
  have hi : A ≤ LinearMap.range (tilt Q r s) := h
  exact (Submodule.finrank_mono hi).trans (LinearMap.finrank_range_le _)

end FibreSlope
