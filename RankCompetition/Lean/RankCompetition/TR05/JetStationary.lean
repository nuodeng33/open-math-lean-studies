module

public import RankCompetition.TR05.JetCorrect
public import Mathlib.Analysis.Calculus.MeanValue

/-!
Equality in a dimension bound forces constant ranges along the corrected path.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open scoped ContDiff
variable {Q V : Type}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ Q] in
private theorem horizontal (B : ℝ × Q → V) (z : Q)
    (h : ∀ᶠ y in 𝓝 ((0:ℝ),z), HasFDerivAt (fun s => B (s,y.2)) (0 : ℝ →L[ℝ] V) y.1) :
    B =ᶠ[𝓝 ((0:ℝ),z)] fun y => B (0,y.2) := by
  obtain ⟨U,hU,T,hT,hUT⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hU
  have hb : Metric.ball (0:ℝ) ε ×ˢ T ∈ 𝓝 ((0:ℝ),z) :=
    prod_mem_nhds (Metric.ball_mem_nhds _ hε) hT
  filter_upwards [hb] with y hy
  let S := Metric.ball (0:ℝ) ε
  have hd (s : ℝ) (hs : s ∈ S) : HasFDerivAt (fun t => B (t,y.2)) (0 : ℝ →L[ℝ] V) s :=
    hUT (show (s,y.2) ∈ U ×ˢ T from ⟨he hs,hy.2⟩)
  exact (convex_ball (0:ℝ) ε).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).hasFDerivWithinAt.fderivWithin
      (Metric.isOpen_ball.uniqueDiffOn s hs)) hy.1 (Metric.mem_ball_self hε)

variable [FiniteDimensional ℝ V]

private theorem vertical (π : V →L[ℝ] Q) (M : Submodule ℝ V)
    (L : ℝ × Q →L[ℝ] V) (hr : finrank ℝ M ≤ finrank ℝ Q)
    (hL : ∀ u, L u ∈ M) (hp : ∀ u, π (L u) = u.2) :
    (∀ s : ℝ, L (s,0) = 0) ∧
      (L.comp (ContinuousLinearMap.inr ℝ ℝ Q)).toLinearMap.range = M := by
  let R := (L.comp (ContinuousLinearMap.inr ℝ ℝ Q)).toLinearMap
  have hr' : Function.Injective R := Function.LeftInverse.injective (g := π)
    (f := R) (fun y => hp (0,y))
  have he : R.range = M := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨w,rfl⟩
      exact hL (0,w)
    rwa [LinearMap.finrank_range_of_inj hr']
  refine ⟨?_,he⟩
  intro s
  have hmem := hL (s,0)
  rw [← he] at hmem
  obtain ⟨y,hy⟩ := hmem
  have hz : y = 0 := (hp (0,y)).symm.trans ((congrArg π hy).trans (hp (s,0)))
  exact hy.symm.trans (hz ▸ map_zero R)

/-- On a family of splittings the rank bound is imposed separately, while
the auxiliary output coordinates and the correcting map are common. -/
theorem stationary (B : ℝ × Q → V) (z : Q) (π : V →L[ℝ] Q)
    (M : ℝ × Q → Submodule ℝ V)
    (hπ : (π ∘ B) =ᶠ[𝓝 ((0:ℝ),z)] Prod.snd)
    (h : ∀ᶠ y in 𝓝 ((0:ℝ),z), DifferentiableAt ℝ B y ∧
      (∀ u, fderiv ℝ B y u ∈ M y) ∧ finrank ℝ (M y) ≤ finrank ℝ Q) :
    ∀ᶠ s in 𝓝 (0:ℝ), M (s,z) = M (0,z) := by
  have hu : ∀ᶠ y in 𝓝 ((0:ℝ),z),
      HasFDerivAt (fun s => B (s,y.2)) (0 : ℝ →L[ℝ] V) y.1 ∧
      (fderiv ℝ (fun q => B (y.1,q)) y.2).toLinearMap.range = M y := by
    filter_upwards [h,hπ.eventuallyEq_nhds] with y hy hp
    obtain ⟨hd,hm,hr⟩ := hy
    have he := (π.hasFDerivAt.comp y hd.hasFDerivAt).unique
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := y)).congr_of_eventuallyEq hp)
    obtain ⟨hx,hw⟩ := vertical π (M y) (fderiv ℝ B y) hr hm
      (fun u => DFunLike.congr_fun he u)
    constructor
    · have hl : HasFDerivAt (fun s => (s,y.2))
          (ContinuousLinearMap.inl ℝ ℝ Q) y.1 :=
        (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
      have hz : (fderiv ℝ B y).comp (ContinuousLinearMap.inl ℝ ℝ Q) = 0 :=
        ContinuousLinearMap.ext fun s => hx s
      rw [← hz]
      exact hd.hasFDerivAt.comp y.1 hl
    · have hl : HasFDerivAt (fun q => (y.1,q))
          (ContinuousLinearMap.inr ℝ ℝ Q) y.2 :=
        (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
      have hw' : fderiv ℝ (fun q => B (y.1,q)) y.2 =
          (fderiv ℝ B y).comp (ContinuousLinearMap.inr ℝ ℝ Q) :=
        (hd.hasFDerivAt.comp y.2 hl).fderiv
      rwa [hw']
  have he := horizontal B z (hu.mono fun _ e => e.1)
  have ht : Tendsto (fun s : ℝ => (s,z)) (𝓝 0) (𝓝 (0,z)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually hu,ht.eventually he.eventuallyEq_nhds] with s hs ha
  have hq : (fun q => B (s,q)) =ᶠ[𝓝 z] fun q => B (0,q) :=
    ha.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)
  exact hs.2.symm.trans ((congrArg (fun L : Q →L[ℝ] V => L.toLinearMap.range)
    hq.fderiv_eq).trans hu.self_of_nhds.2)

end RankCompetition.TR05.Jet
