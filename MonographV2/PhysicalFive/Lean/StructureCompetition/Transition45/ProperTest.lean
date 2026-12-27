module

public import StructureCompetition.Transition45.Generic

/-! A nonidentity at one witness makes an analytic equality exceptional throughout the connected chamber. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P S : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup S] [NormedSpace ℝ S] {U : Set P} {f g : P → S} {x : P}

theorem analytic_test (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U) (hx : x ∈ U) (he : f x ≠ g x) :
    Generic U (fun q => f q ≠ g q) := by
  constructor
  · intro y hy ne
    have hz : f y-g y ≠ 0 := sub_ne_zero.mpr ne
    exact (((hf y hy).continuousAt.sub (hg y hy).continuousAt).eventually_ne hz).mono
      fun _ h => sub_ne_zero.mp h
  intro y hy fail
  have eq : f =ᶠ[𝓝 y] g := fail.mono fun _ notne => not_not.mp notne
  exact he (hf.eqOn_of_preconnected_of_eventuallyEq hg hc hy eq hx)

theorem analytic_guard (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℝ f U) (hx : x ∈ U) (he : f x ≠ 0) :
    Generic U (fun q => f q ≠ 0) := analytic_test hc hf (fun _ _ => analyticAt_const) hx he

end
end StructureCompetition.Transition45
