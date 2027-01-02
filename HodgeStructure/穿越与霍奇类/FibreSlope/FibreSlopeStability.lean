import FibreSlopeRelation

namespace FibreSlope

open Finset
open scoped Classical

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {A : Submodule ℚ V} {Q : W →ₗ[ℚ] V} {r : W →ₗ[ℚ] A}
variable {S : Submodule ℚ V}
variable {ι : Type*} [Fintype ι] {d : ι → ℚ} {z : ι → W}

theorem stable_relation (hr : Function.Injective r) (hs : Disjoint S A)
    (hz : ∀ i, tilt Q r (d i) (z i) ∈ S) (h : ∑ i, z i = 0) (t : ℚ) :
    ∑ i, (d i - t) • z i = 0 := by
  simp only [sub_smul, sum_sub_distrib, ← smul_sum]
  rw [step hr hs hz h, h, smul_zero, sub_zero]

omit [Fintype ι] in
theorem stable_targets (hz : ∀ i, tilt Q r (d i) (z i) ∈ S) (u : ι → ℚ) :
    ∀ i, tilt Q r (d i) (u i • z i) ∈ S := by
  intro i
  rw [map_smul]
  exact S.smul_mem _ (hz i)

end FibreSlope
