module

public import RankCompetition.TR05.JetIndependent
public import RankCompetition.TR05.MovingCurve
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
A polynomial family whose derivative preserves its image on the regular locus.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {D Q : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [Fintype Q]

/-- Vanishing of the Grassmann derivative on the regular locus forces
the whole polynomial family to stay in the initial space. -/
theorem flat_line {B : ℝ → D →ₗ[ℝ] (Q → ℝ)} (hb : ∀ a, PMap (fun x => B x a))
    (hz : Growth.Maximal B 0) (hf : ∀ t, Growth.Maximal B t → Flat B t 1)
    (x : ℝ) : (B x).range ≤ (B 0).range := by
  obtain ⟨S,π,L,hs⟩ := split_near hb hz
  obtain ⟨δ,hδ,hs'⟩ := Metric.eventually_nhds_iff.mp hs
  have hm : (0:ℝ) ∈ Metric.ball (0:ℝ) δ := Metric.mem_ball_self hδ
  have hmax (t : ℝ) (ht : t ∈ Metric.ball (0:ℝ) δ) : Growth.Maximal B t := by
    let R : (B 0).range →ₗ[ℝ] (Q → ℝ) :=
      ((B t).comp (L t).toLinearMap).comp (B 0).range.subtype
    have hi : Function.Injective R := by
      rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro z he
      apply Subtype.ext
      apply (hs' hm).2.2 _ z.property
      rw [← (hs' ht).2.1 z.val]
      change π (R z) = 0
      rw [he,map_zero]
    intro y
    refine (hz y).trans ?_
    rw [← LinearMap.finrank_range_of_inj hi]
    exact Submodule.finrank_mono (show R.range ≤ (B t).range from by
      rintro _ ⟨w,rfl⟩; exact ⟨L t w.val,rfl⟩)
  rintro v ⟨a,rfl⟩
  let T := (B 0).comp (L 0).toLinearMap
  have hp : PMap (fun t => T (B t a)) := (PMap.linear T).comp (hb a)
  have he : (fun t => T (B t a)) =ᶠ[𝓝 (0:ℝ)] fun t => B t a := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with t ht
    let z := B t a
    let g (s : ℝ) := B s (L s z)
    have hg (s : ℝ) (h : s ∈ Metric.ball (0:ℝ) δ) : HasDerivAt g 0 s := by
      refine projection_stationary (γ:=id) (π:=π) hb (hasDerivAt_id s)
        (hf s (hmax s h)) ?_ z
      filter_upwards [Metric.isOpen_ball.mem_nhds h] with w hw
      exact hs' hw
    have hc : g 0 = g t :=
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) δ).isPreconnected
        (fun s hs => (hg s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hg s hs).deriv) hm ht
    exact hc.trans ((hs' ht).retract (LinearMap.mem_range_self _ a))
  have ha := AnalyticOnNhd.eq_of_eventuallyEq
    (show AnalyticOnNhd ℝ (fun t => T (B t a)) Set.univ from
      fun s _ => analytic_vector hp s)
    (fun s _ => analytic_vector (hb a) s) he
  exact ⟨L 0 (B x a),congrFun ha x⟩

end RankCompetition.TR05.Jet
