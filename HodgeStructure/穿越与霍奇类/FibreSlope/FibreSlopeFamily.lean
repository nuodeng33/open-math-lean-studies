import FibreSlopeFixed

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}
variable {ι : Type*} [Fintype ι] {d : ι → ℚ} {z : ι → W}

variable {J : ι → Type*} [∀ i, Fintype (J i)]

theorem list_independent (hr : Function.Injective r) (hs : Disjoint S A)
    (hd : Function.Injective d) (z : (i : ι) → J i → W)
    (hz : ∀ i j, tilt Q r (d i) (z i j) ∈ S)
    (hl : ∀ i, LinearIndependent ℚ (z i)) :
    LinearIndependent ℚ (fun ij : Sigma J => z ij.1 ij.2) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro g h ij
  let u (i : ι) := ∑ j, g ⟨i,j⟩ • z i j
  have hu : ∑ i, u i = 0 := by
    rw [Fintype.sum_sigma] at h
    exact h
  have hv : ∀ i, tilt Q r (d i) (u i) ∈ S := by
    intro i
    unfold u
    rw [map_sum]
    refine S.sum_mem (fun j _ => ?_)
    rw [map_smul]
    exact S.smul_mem _ (hz i j)
  exact Fintype.linearIndependent_iff.mp (hl ij.1)
    (fun j => g ⟨ij.1,j⟩) (separate hr hs hd hv hu ij.1) ij.2

end FibreSlope
