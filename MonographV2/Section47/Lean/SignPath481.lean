module
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Ch4Geom.M058

/-! A form of the positive matrix path suitable for punctured relative maps. -/
public section
namespace MultiplicationBudget.DropUnion.Twisted481
open Set
noncomputable section

namespace SignComparison

theorem linear_path (L : (Fin 25 → ℝ) →ₗ[ℝ] (Fin 25 → ℝ)) (hd : 0 < L.det) :
    ∃ H : unitInterval × (Fin 25 → ℝ) → (Fin 25 → ℝ), Continuous H ∧
      (∀ z, H (0,z) = z) ∧ (∀ z, H (1,z) = L z) ∧
      ∀ t z, z ≠ 0 → H (t,z) ≠ 0 := by
  obtain ⟨g,hg,h₀,h₁,hdet⟩ :=
    positive_determinant_matrix_path 0 L.toMatrix' (by rw [LinearMap.det_toMatrix']; exact hd)
  refine ⟨fun q => (g q.1).mulVec q.2, ?_, ?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    simp only [Matrix.mulVec, dotProduct]
    apply continuous_finsetSum
    intro j _
    exact (((continuous_apply j).comp ((continuous_apply i).comp
      (hg.comp (continuous_subtypeVal.comp continuous_fst))))).mul
      ((continuous_apply j).comp continuous_snd)
  · intro z
    change (g 0).mulVec z = z
    rw [h₀, Matrix.one_mulVec]
  · intro z
    change (g 1).mulVec z = L z
    rw [h₁, LinearMap.toMatrix'_mulVec]
  · intro t z hz he
    apply hz
    apply Matrix.mulVec_injective_iff_isUnit.mpr
      ((g t).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (hdet t t.property).ne'))
    rw [Matrix.mulVec_zero]
    exact he

#print axioms linear_path
end SignComparison
end
end MultiplicationBudget.DropUnion.Twisted481
end
