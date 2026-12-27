module

public import StructureCompetition.Transition45.LiftSheets
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Directional jets on the solved graph of the first rows. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {p : P} {a : X} {t : ℝ} {F : P × (X × ℝ) → Y × ℝ}
    {v : P × ℝ → X} {s : Bool → P → ℝ} {w : P → ℝ}
variable {H : P × (X × ℝ) → ℝ}

def velocity (v : P × ℝ → X) (z : P × ℝ) := fderiv ℝ v z (0,1)
def direction (P : Type*) [Zero P] (k : X) := ((0:P),k,(1:ℝ))

theorem velocity_analytic [CompleteSpace X] (h : AnalyticAt ℝ v (p,t)) :
    AnalyticAt ℝ (velocity v) (p,t) :=
  ((ContinuousLinearMap.apply ℝ X ((0,1) : P × ℝ)).analyticAt _).comp h.fderiv

theorem velocity_derivative (h : AnalyticAt ℝ v (p,t)) :
    HasDerivAt (fun r => v (p,r)) (velocity v (p,t)) t := by
  have hd : HasFDerivAt (fun x : ℝ => (p,x)) (.inr ℝ P ℝ) t :=
    (hasFDerivAt_const p t).prodMk (hasFDerivAt_id _)
  exact (h.hasStrictFDerivAt.hasFDerivAt.comp t hd).hasDerivAt

theorem graph_derivative (h : AnalyticAt ℝ v (p,t)) :
    HasDerivAt (fun r => liftPoint v (p,r)) (direction P (velocity v (p,t))) t :=
  (hasDerivAt_const _ _).prodMk ((velocity_derivative h).prodMk (hasDerivAt_id' _))

theorem along_graph (hv : AnalyticAt ℝ v (p,t))
    (h : AnalyticAt ℝ H (liftPoint v (p,t))) :
    vertical (H ∘ liftPoint v) (p,t) =
      fderiv ℝ H (liftPoint v (p,t)) (direction P (velocity v (p,t))) := by
  exact (vertical_deriv (h.comp (lift_analytic hv))).unique
    (h.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt t (graph_derivative hv))

theorem along_twice [CompleteSpace X] (hv : AnalyticAt ℝ v (p,t))
    (h : AnalyticAt ℝ H (liftPoint v (p,t)))
    (zero : ∀ y : X × ℝ, fderiv ℝ H (liftPoint v (p,t)) (0,y) = 0) :
    let z := liftPoint v (p,t)
    let k := direction P (velocity v (p,t))
    vertical (vertical (H ∘ liftPoint v)) (p,t) = fderiv ℝ (fderiv ℝ H) z k k := by
  have hu : Tendsto (fun r => (p,r)) (𝓝 t) (𝓝 (p,t)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  have sx := hu.eventually hv.eventually_analyticAt
  have sy := (graph_derivative hv).continuousAt.eventually h.eventually_analyticAt
  have hd := h.fderiv.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt t (graph_derivative hv)
  have hk := (hasDerivAt_const t (0:P)).prodMk
    ((velocity_derivative (velocity_analytic hv)).prodMk (hasDerivAt_const t (1:ℝ)))
  have hh := hd.clm_apply hk
  have he := vertical_deriv (vertical_analytic (h.comp (lift_analytic hv)))
  refine (he.unique (hh.congr_of_eventuallyEq ?_)).trans ?_
  · filter_upwards [sx,sy] with r ha hb using along_graph ha hb
  rw [Function.comp_apply,zero,add_zero]
  rfl

end
end StructureCompetition.Transition45
