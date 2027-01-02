import FibreSlopeIndependent

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}
variable {ι : Type*} [Fintype ι] {d : ι → ℚ} {z : ι → W}

theorem dimension [FiniteDimensional ℚ W] (hr : Function.Injective r)
    (hs : Disjoint S A) (hd : Function.Injective d)
    (hz : ∀ i, tilt Q r (d i) (z i) ∈ S) (hn : ∀ i, z i ≠ 0) :
    Fintype.card ι ≤ Module.finrank ℚ W :=
  (independent hr hs hd hz hn).fintype_card_le_finrank

theorem lift_dim [FiniteDimensional ℚ V] (hr : Function.Injective r) :
    Module.finrank ℚ W ≤ Module.finrank ℚ A :=
  LinearMap.finrank_le_finrank_of_injective hr

end FibreSlope
