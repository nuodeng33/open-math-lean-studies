import FibreSlopeFamily

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}
variable {ι : Type*} [Fintype ι] {d : ι → ℚ} {z : ι → W}

theorem list_size [FiniteDimensional ℚ W] {J : ι → Type*} [∀ i, Fintype (J i)]
    (hr : Function.Injective r) (hs : Disjoint S A)
    (hd : Function.Injective d) (z : (i : ι) → J i → W)
    (hz : ∀ i j, tilt Q r (d i) (z i j) ∈ S)
    (hl : ∀ i, LinearIndependent ℚ (z i)) :
    ∑ i, Fintype.card (J i) ≤ Module.finrank ℚ W := by
  rw [← Fintype.card_sigma]
  exact (list_independent hr hs hd z hz hl).fintype_card_le_finrank

end FibreSlope
