module

public import RankCompetition.TR05.MovingSpan
public import Mathlib.Analysis.ODE.ExistUnique

/-!
A vector field whose column derivatives remain inside the moving
space transports every column in a fixed subspace along its local flow.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence

variable {X D V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {B : X → D →ₗ[ℝ] V} {Q : Submodule ℝ V}
    {π : V →L[ℝ] Q} {L : X → V →L[ℝ] D}

/-- Infinitesimal constancy is tested column by column. -/
def Flat (B : X → D →ₗ[ℝ] V) (x w : X) : Prop :=
  ∀ a, ∃ b ∈ (B x).range, HasDerivAt (fun t : ℝ => B (x + t • w) a) b 0

theorem straight (x w : X) : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add x

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ D] [FiniteDimensional ℝ V]

set_option maxHeartbeats 650000 in
theorem track {γ : ℝ → X} {t : ℝ} {u : X}
    (hb : ∀ a, PMap (fun x => B x a))
    (hg : HasDerivAt γ u t)
    (hf : Flat B (γ t) u)
    {f : ℝ → D} {w : D} (h : HasDerivAt f w t) :
    ∃ b ∈ (B (γ t)).range, HasDerivAt (fun s => B (γ s) (f s)) b t := by
  let A (x : X) := (B x).toContinuousLinearMap
  let R := fderiv ℝ A (γ t)
  have hA : HasFDerivAt A R (γ t) :=
    ((op_smooth hb).differentiable one_ne_zero _).hasFDerivAt
  obtain ⟨b,hb',he⟩ := hf (f t)
  have ha : HasFDerivAt A R (γ t + (0:ℝ) • u) := by simpa using hA
  have hh := (ha.comp_hasDerivAt 0 (straight (γ t) u)).clm_apply (hasDerivAt_const 0 (f t))
  have hr : R u (f t) = b := by
    have he' : HasDerivAt (fun s : ℝ => B (γ t + s • u) (f t)) (R u (f t)) 0 := by
      simp only [map_zero,add_zero,Function.comp_apply] at hh
      exact hh
    exact he'.unique he
  refine ⟨R u (f t) + B (γ t) w,Submodule.add_mem _ (hr.symm ▸ hb')
    (LinearMap.mem_range_self _ _),?_⟩
  exact (hA.comp_hasDerivAt t hg).clm_apply h

theorem projection_stationary {γ : ℝ → X} {t : ℝ} {u : X}
    (hb : ∀ a, PMap (fun x => B x a))
    (hg : HasDerivAt γ u t)
    (hf : Flat B (γ t) u)
    (hs : ∀ᶠ s in 𝓝 t, Split B Q π L (γ s)) (v : V) :
    HasDerivAt (fun s => B (γ s) (L (γ s) v)) 0 t := by
  have hv := hs.self_of_nhds
  have hl : DifferentiableAt ℝ (fun x => L x v) (γ t) :=
    (hv.1.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  obtain ⟨b,hm,he⟩ := track hb hg hf
    (f:=fun s => L (γ s) v) (hl.hasFDerivAt.comp_hasDerivAt t hg)
  have hp := (π.hasFDerivAt.comp_hasDerivAt t he)
  have hk : HasDerivAt (fun _ : ℝ => π v) (π b) t := by
    apply hp.congr_of_eventuallyEq
    exact hs.mono fun s h => (h.2.1 v).symm
  have hb₀ := hv.2.2 b hm (hk.unique (hasDerivAt_const _ _))
  exact hb₀ ▸ he

theorem frozen (hb : ∀ a, PMap (fun x => B x a))
    {z : X} {H : X → X} (hH : ContDiffAt ℝ 1 H z)
    (hs : ∀ᶠ x in 𝓝 z, Split B Q π L x)
    (hf : ∀ᶠ x in 𝓝 z, Flat B x (H x)) :
    ∃ γ : ℝ → X, γ 0 = z ∧ HasDerivAt γ (H z) 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (B (γ t)).range ≤ (B z).range := by
  let _ := FiniteDimensional.completeSpace ℝ X
  obtain ⟨γ,hg,ε,hε,hd⟩ :=
    hH.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have ht := hd 0 ⟨by linarith,by linarith⟩
  rw [hg] at ht
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt γ (H (γ t)) t ∧
      Split B Q π L (γ t) ∧ Flat B (γ t) (H (γ t)) := by
    have hc : Tendsto γ (𝓝 0) (𝓝 z) := hg ▸ ht.continuousAt
    exact (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : (0:ℝ)-ε < 0)
      (by linarith : (0:ℝ)<0+ε)) hd).and (hc.eventually (hs.and hf))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hh
  have hm : (0:ℝ) ∈ Metric.ball (0:ℝ) δ := Metric.mem_ball_self hδ
  refine ⟨γ,hg,ht,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with t h
  intro v hv
  let g (s : ℝ) := B (γ s) (L (γ s) v)
  have hg' (s : ℝ) (hs' : s ∈ Metric.ball (0:ℝ) δ) : HasDerivAt g 0 s := by
    obtain ⟨h₁,_,h₂⟩ := hδ' hs'
    refine projection_stationary (Q:=Q) (π:=π) hb h₁ h₂ ?_ v
    filter_upwards [Metric.isOpen_ball.mem_nhds hs'] with s' hs''
    exact (hδ' hs'').2.1
  have he : g t = g 0 :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) δ).isPreconnected
      (fun s h' => (hg' s h').differentiableAt.differentiableWithinAt)
      (fun s h' => (hg' s h').deriv) h hm
  have hv' : g t = v := (hδ' h).2.1.retract hv
  refine ⟨L z v,?_⟩
  have e := he.symm.trans hv'
  simpa only [g,hg] using e

end RankCompetition.TR05.Confluence
