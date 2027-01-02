import FibreSlopeZero

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}
variable {ι : Type*} [Fintype ι] {d : ι → ℚ} {z : ι → W}

theorem many [FiniteDimensional ℚ W] (hr : Function.Injective r) (hs : Disjoint S A)
    (hd : Function.Injective d) (Q : W →ₗ[ℚ] V) :
    ∑ i, Module.finrank ℚ (Submodule.comap (tilt Q r (d i)) S) ≤
        Module.finrank ℚ W := by
  let T (i : ι) := Submodule.comap (tilt Q r (d i)) S
  let J (i : ι) := Fin (Module.finrank ℚ (T i))
  let z (i : ι) (j : J i) := ((Module.finBasis ℚ (T i)) j : W)
  have hz : ∀ i j, tilt Q r (d i) (z i j) ∈ S :=
    fun i j => ((Module.finBasis ℚ (T i)) j).property
  have hl : ∀ i, LinearIndependent ℚ (z i) := by
    intro i
    exact (Module.finBasis ℚ (T i)).linearIndependent.map' (T i).subtype
      (LinearMap.ker_eq_bot.mpr (T i).subtype_injective)
  simpa only [J, T, Fintype.card_fin] using list_size hr hs hd z hz hl

end FibreSlope
