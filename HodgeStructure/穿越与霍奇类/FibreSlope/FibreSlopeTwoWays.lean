import FibreSlopeExchange

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}
variable {ι : Type*} [Fintype ι] {d : ι → ℚ} {z : ι → W}

theorem two_ways (h : ∑ i, z i = 0) (Q : W →ₗ[ℚ] V)
    (r : W →ₗ[ℚ] A) (d : ι → ℚ) :
    ∑ i, tilt Q r (d i) (z i) = (r (∑ i, d i • z i) : V) := by
  change _ = A.subtype (r _)
  simp only [tilt_eval, sum_add_distrib, map_sum, map_smul, Submodule.subtype_apply]
  rw [← map_sum, h, map_zero, zero_add]

end FibreSlope
