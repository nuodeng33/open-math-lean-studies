module

public import StructureCompetition.Transition45.Centers

/-! The first variation of an analytic path vanishes exactly as needed for a quadratic displacement bound. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

open Asymptotics

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℝ → A}

theorem quadratic_rate (ha : AnalyticAt ℝ f 0) (hd : HasDerivAt f 0 0) :
    (fun t => f t-f 0) =O[𝓝 (0:ℝ)] (fun t => t^2) := by
  obtain ⟨A,hA⟩ := ha
  have eq := hA.hasFDerivAt.unique hd.hasFDerivAt
  have hz : A 1 = 0 := by
    apply (continuousMultilinearCurryFin1 ℝ _ _).injective
    rw [eq,map_zero]
    apply ContinuousLinearMap.ext_ring
    simp
  have bound := hA.isBigO_sub_partialSum_pow 2
  refine bound.congr ?_ ?_
  · intro x
    simp only [FormalMultilinearSeries.partialSum,Finset.sum_range_succ]
    rw [hA.coeff_zero,hz]
    simp
  intro x
  rw [Real.norm_eq_abs,sq_abs]

end
end StructureCompetition.Transition45
