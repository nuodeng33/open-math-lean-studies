module

public import StructureCompetition.Transition45.QuadraticRate

/-! A zero first variation of the table causes only quadratic motion of the common four-wall intersection. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {p : B} {q r : ℝ} {x : Shape} {W S : (ℝ × B) × Shape → Shape}
    {V : Set ((ℝ × B) × Shape)} {σ : Signs}
open Metric

open Asymptotics

def path (S : (ℝ × B) × Shape → Shape) (p : B) (τ : ℝ) := S ((τ,p),0)

theorem SignedNeighborhood.path_analytic (h : SignedNeighborhood W S (0,p) x r V) :
    AnalyticAt ℝ (path S p) 0 :=
  h.chart.inverse.comp_of_eq ((analyticAt_id.prod analyticAt_const).prod analyticAt_const) rfl

theorem SignedNeighborhood.path_derivative (h : SignedNeighborhood W S (0,p) x r V)
    (flat : fderiv ℝ W ((0,p),x) ((1,0),0) = 0) :
    HasDerivAt (path S p) 0 0 := by
  have hd := h.path_analytic.differentiableAt.hasDerivAt
  let z := fun τ => ((τ,p),path S p τ)
  have hz : HasDerivAt z ((1,0),deriv (path S p) 0) 0 :=
    ((hasDerivAt_id' 0).prodMk (hasDerivAt_const _ _)).prodMk hd
  have ht : HasFDerivAt W (fderiv ℝ W ((0,p),x)) (z 0) := by
    rw [show z 0 = ((0,p),x) by simp [z,path,h.chart.start]]
    exact h.chart.analytic.hasStrictFDerivAt.hasFDerivAt
  have eq : W ∘ z =ᶠ[𝓝 0] fun _ => (0:Shape) := by
    have hn : Tendsto (fun τ => ((τ,p),(0:Shape))) (𝓝 (0:ℝ)) (𝓝 ((0,p),0)) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
    exact hn.eventually h.chart.right
  have d := (ht.comp_hasDerivAt _ hz).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq eq)
  have sum (v : Shape) : ((1,0),v) = ((1,0),(0:Shape)) + ((0:ℝ × B),v) := by simp
  rw [sum,map_add,flat,zero_add] at d
  have id : deriv (path S p) 0 = 0 :=
    ContinuousLinearMap.IsInvertible.injective h.chart.regular (d.trans (map_zero _).symm)
  rwa [id] at hd

theorem SignedNeighborhood.displacement (h : SignedNeighborhood W S (0,p) x r V)
    (flat : fderiv ℝ W ((0,p),x) ((1,0),0) = 0) :
    (fun τ => path S p τ-x) =O[𝓝 (0:ℝ)] (fun τ => τ^2) := by
  have he := quadratic_rate h.path_analytic (h.path_derivative flat)
  rwa [show path S p 0 = x from h.chart.start] at he

end
end StructureCompetition.Transition45
