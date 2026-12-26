module

public import RankCompetition.TR05.MovingCurve

/-!
Differentiate an inclusion in a moving column span. The derivative
of a choice of coefficients contributes only to the original image.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence

variable {X D V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ D] [FiniteDimensional ℝ V]

set_option maxHeartbeats 660000 in
theorem residual {B : X → D →ₗ[ℝ] V} {Q : Submodule ℝ V}
    {π : V →L[ℝ] Q} {L : X → V →L[ℝ] D} {f : X → V}
    {x w : X} {g b : V}
    (hb : ∀ u, PMap (fun y => B y u))
    (hf : PMap f)
    (hs : ∀ᶠ y in 𝓝 x, Split B Q π L y ∧ f y ∈ (B y).range)
    (hg : HasDerivAt (fun t : ℝ => f (x+t • w)) g 0)
    (hc : HasDerivAt (fun t : ℝ => B (x+t • w) (L x (f x))) b 0) :
    g - b ∈ (B x).range := by
  let A (z : X) := (B z).toContinuousLinearMap
  let u (z : X) := L z (f z) - L x (f x)
  have hu : DifferentiableAt ℝ u x :=
    (((hs.self_of_nhds.1.1.clm_apply (pmap_smooth hf).contDiffAt).sub
      contDiffAt_const).differentiableAt one_ne_zero)
  let path (t : ℝ) := x + t • w
  have hz : path 0 = x := by simp [path]
  have ha : HasFDerivAt A (fderiv ℝ A x) (path 0) := by
    rw [hz]
    exact ((op_smooth hb).differentiable one_ne_zero x).hasFDerivAt
  have hd : HasFDerivAt u (fderiv ℝ u x) (path 0) := by
    rw [hz];exact hu.hasFDerivAt
  have hl : HasDerivAt path w 0 := straight x w
  have hh := (ha.comp_hasDerivAt 0 hl).clm_apply (hd.comp_hasDerivAt 0 hl)
  have hi : Tendsto path (𝓝 0) (𝓝 x) := hz ▸ hl.continuousAt
  have he : HasDerivAt (fun t => A (path t) (u (path t))) (g-b) 0 := by
    refine (hg.sub hc).congr_of_eventuallyEq ?_
    filter_upwards [hi.eventually hs] with t ht
    change B (path t) (L (path t) (f (path t)) - L x (f x)) =
      f (path t) - B (path t) (L x (f x))
    rw [map_sub,ht.1.retract ht.2]
  have h := hh.unique he
  rw [← h]
  simp only [Function.comp_apply,hz,show u x = 0 from sub_self _,map_zero,zero_add]
  exact LinearMap.mem_range_self _ _

end RankCompetition.TR05.Confluence
