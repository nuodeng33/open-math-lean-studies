import KSFullLattice
import Mathlib.Geometry.Manifold.ContMDiff.Basic

namespace KSTorus.Mark
open KSClifford Topology Filter
open scoped Matrix Manifold ContDiff
noncomputable section
variable {N : Type*} [Fintype N] [DecidableEq N] (P : Mark N)

instance modelCharts : ChartedSpace P.Space (T N) where
  atlas := Set.range P.chart
  chartAt := P.chart
  mem_chart_source := P.source
  chart_mem_atlas x := ⟨x,rfl⟩

instance manifold : IsManifold 𝓘(ℂ,P.Space) ω (T N) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ z hz
  apply ContDiffAt.contDiffWithinAt
  have a : (P.chart x).symm z ∈ (P.chart y).source := hz.1.2
  rw [P.chartInverse] at a
  have c : ContDiffAt ℂ ω (fun w => P.chart y (P.exp z) + (w-z)) z := by fun_prop
  change ContDiffAt ℂ ω (fun w => P.chart y ((P.chart x).symm w)) z
  rw [P.chartInverse]
  exact c.congr_of_eventuallyEq (P.transition a)

end
end KSTorus.Mark
