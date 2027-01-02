import FibreSlopeMany

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}
variable {ι : Type*} [Fintype ι] {d : ι → ℚ} {z : ι → W}

theorem shifts [FiniteDimensional ℚ W] [FiniteDimensional ℚ V]
    (hr : Function.Injective r) (hs : Disjoint S A)
    (hd : Function.Injective d) (Q : W →ₗ[ℚ] V) :
    ∑ i, Module.finrank ℚ ((tilt Q r (d i)).range ⊓ S : Submodule ℚ V) ≤
        Module.finrank ℚ W := by
  refine le_trans ?_ (many hr hs hd Q)
  apply sum_le_sum
  intro i _
  rw [← Submodule.map_comap_eq]
  exact Submodule.finrank_map_le _ _

theorem shifts_budget [FiniteDimensional ℚ W] [FiniteDimensional ℚ V]
    (hr : Function.Injective r) (hs : Disjoint S A)
    (hd : Function.Injective d) (Q : W →ₗ[ℚ] V) :
    ∑ i, Module.finrank ℚ ((tilt Q r (d i)).range ⊓ S : Submodule ℚ V) ≤
        Module.finrank ℚ A :=
  (shifts hr hs hd Q).trans (lift_dim hr)

end FibreSlope
