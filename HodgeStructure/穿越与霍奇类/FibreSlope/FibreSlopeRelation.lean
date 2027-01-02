import FibreSlopeTwoWays

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}
variable {ι : Type*} [Fintype ι] {d : ι → ℚ} {z : ι → W}

theorem step (hr : Function.Injective r) (hs : Disjoint S A)
    (hz : ∀ i, tilt Q r (d i) (z i) ∈ S) (h : ∑ i, z i = 0) :
    ∑ i, d i • z i = 0 := by
  have hsum := S.sum_mem (t := univ) (f := fun i => tilt Q r (d i) (z i)) (fun i _ => hz i)
  rw [two_ways h Q r d] at hsum
  apply hr
  rw [map_zero]
  exact Subtype.ext (Submodule.disjoint_def.mp hs _ hsum (r _).property)

end FibreSlope
