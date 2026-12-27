import ActualReconstructionRank
import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace StructureCompetition.Physical45.CompensationRoots
open Marks45
noncomputable section

variable {Z Y : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
 [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Y]

/-- The recovered differential is square, so injectivity gives actual
regularity in the original 39-dimensional chart. -/
theorem regular_of_reconstruction {F : Z → Y} {z : Z}
 (hd : Module.finrank ℝ Z = Module.finrank ℝ Y)
 (hf : DifferentiableAt ℝ F z)
 (hi : Function.Injective (fderiv ℝ F z)) : Regular F z := by
 let L := ((fderiv ℝ F z).toLinearMap.linearEquivOfInjective hi hd).toContinuousLinearEquiv
 exact ⟨L, hf.hasFDerivAt⟩

theorem chart_finrank : Module.finrank ℝ Chart = 39 := by
 simp [Chart,Eleven,Thirteen,Module.finrank_prod]
#print axioms regular_of_reconstruction
#print axioms chart_finrank
end
end StructureCompetition.Physical45.CompensationRoots
