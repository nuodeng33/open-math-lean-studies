import FibreSlopeCondition

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}

theorem range_bound [FiniteDimensional ℚ W] [FiniteDimensional ℚ V]
    (hr : Function.Injective r) (Q : W →ₗ[ℚ] V) (s : ℚ) :
    Module.finrank ℚ (LinearMap.range (tilt Q r s)) ≤ Module.finrank ℚ A :=
  (LinearMap.finrank_range_le _).trans (lift_dim hr)

theorem whole [FiniteDimensional ℚ W] [FiniteDimensional ℚ V]
    (hr : Function.Injective r) {s : ℚ} (hs : A ≤ S)
    (ht : ∀ x ∈ S, Solves Q r s x) : A = S := by
  have hin : S ≤ LinearMap.range (tilt Q r s) := ht
  exact Submodule.eq_of_le_of_finrank_le hs
    ((Submodule.finrank_mono hin).trans (range_bound hr Q s))

end FibreSlope
