module

public import StructureCompetition.SignedGluing.CoefficientBound

/-!
# Lipschitz control on an arbitrary compact domain

SIGNED-GLUING.md §2. No convexity of the compact set or its domain
of definition is needed.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set E} {f : E → F}

theorem uniform_lipschitz (hA : IsCompact A) (hf : ∀ x ∈ A, ContDiffAt ℝ 1 f x) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) ≤ L*dist x y := by
  have hl : LocallyLipschitzOn A f := by
    intro x hx
    obtain ⟨K,V,hV,hK⟩ := (hf x hx).exists_lipschitzOnWith
    exact ⟨K,V,mem_nhdsWithin_of_mem_nhds hV,hK⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact hA
  exact ⟨max 1 K,le_max_left ..,fun x hx y hy => (hK.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)⟩

theorem uniform_smooth (hA : IsCompact A) (hf : ∀ x ∈ A, ContDiffAt ℝ 1 f x) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x ∈ A, ‖f x‖ ≤ L ∧ ∀ y ∈ A, dist (f x) (f y) ≤ L*dist x y := by
  obtain ⟨L,hL,hh⟩ := uniform_lipschitz hA hf
  have hc : ContinuousOn f A := fun _ hx => (hf _ hx).continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := hA.exists_bound_of_continuousOn hc
  exact ⟨max K L,hL.trans (le_max_right ..),fun x hx =>
    ⟨(hK x hx).trans (le_max_left ..),fun y hy => (hh x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)⟩⟩

end
end StructureCompetition.SignedGluing
