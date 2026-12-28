import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Filter
open scoped Topology
namespace MF25.RegOpen
abbrev Input := (Fin 12 → ℝ) × (Fin 5 → ℝ) × ℝ × (Fin 5 → ℝ)
abbrev Output := Fin 23 → ℝ
theorem image_nhds (f : Input → Output) (a : AnalyticAt ℝ f 0)
    (r : Function.Injective (fderiv ℝ f 0)) {T : Set Input} (hT : T ∈ 𝓝 0) :
    f '' T ∈ 𝓝 (f 0) := by
  have dim : Module.finrank ℝ Input = Module.finrank ℝ Output := by
    norm_num [Input,Output,Module.finrank_prod,Module.finrank_pi]
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ f 0).toLinearMap) dim).mp r
  rw [←a.hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr surj)]
  exact Filter.mem_map.mpr (Filter.mem_of_superset hT (Set.subset_preimage_image f T))

#print axioms image_nhds
end MF25.RegOpen
