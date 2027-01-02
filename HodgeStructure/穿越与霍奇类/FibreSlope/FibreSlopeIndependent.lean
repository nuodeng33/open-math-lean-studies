import FibreSlopeSeparate

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}
variable {ι : Type*} [Fintype ι] {d : ι → ℚ} {z : ι → W}

theorem independent (hr : Function.Injective r) (hs : Disjoint S A)
    (hd : Function.Injective d) (hz : ∀ i, tilt Q r (d i) (z i) ∈ S)
    (hn : ∀ i, z i ≠ 0) : LinearIndependent ℚ z := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro g h i
  have e := separate hr hs hd (stable_targets hz g) h i
  exact (smul_eq_zero.mp e).resolve_right (hn i)

end FibreSlope
