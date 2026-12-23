module

public import StructureCompetition.BinaryForms.LiftedArc

/-! At every interior point of a lifted edge the one-sided quotient is the reciprocal angular speed minus one. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open Metric

variable {d : ℕ} {P : ℝ[X]} {x y a t c : ℝ} {A : ℕ → ℂ} {B : ℂ → ℂ} {φ : ℝ → ℝ}

def EdgeSlope (B : ℂ → ℂ) (s k : ℝ) :=
  Tendsto (fun r => potential B (radiusPoint (cis s) r)/(1-r)) (𝓝[<] 1) (𝓝 k)

theorem ClosedRatio.agrees_local {H : ℂ[X]} (h : ClosedRatio d H B) {q : ℂ}
    (hq : ‖q‖=1) (hn : (diskCritical d H).eval (inverseTrace B q)≠0) :
    ∃ T, LocalRatio d H q (B q) T ∧ T=ᶠ[𝓝[closedBall 0 1] q] B := by
  obtain ⟨T,hT⟩ := local_ratio h.data.positive (h.boundary_root hq) hn
  have hv := h.closed q (mem_closed_disk.mpr hq.le)
  refine ⟨T,hT,hT.matches (w := id) (tendsto_id.mono_left nhdsWithin_le_nhds)
    hv.tendsto ?_⟩
  exact eventually_mem_nhdsWithin.mono (fun _ hw => (h.graph hw).2.2)

theorem LiftedArc.slope (h : LiftedArc d B x y a φ)
    (ha : FourierData d P A) (hb : ClosedRatio d (diskPolynomial d A) B)
    (hg : FullArc d P x y) (ht : t∈Ioo x y)
    (hc : 0<c) (hd : HasDerivAt φ c t) : EdgeSlope B (φ t) (c⁻¹-1) := by
  have hn : (diskCritical d (diskPolynomial d A)).eval (inverseTrace B (cis (φ t)))≠0 := by
    rw [h.values _ ht,Ne,ha.disk_critical_zero]
    exact hg.regular _ ht
  obtain ⟨T,hT,he⟩ := hb.agrees_local (circle_norm _) hn
  have hv : Tendsto (fun u => cis (φ u)) (𝓝 t) (𝓝[closedBall 0 1] (cis (φ t))) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_cis.comp h.cont).tendsto _,
      Eventually.of_forall (fun _ => mem_closed_disk.mpr (circle_norm _).le)⟩
  have hm : ∀ᶠ u in 𝓝 t, inverseTrace T (cis (φ u))=cis u := by
    filter_upwards [hv.eventually he,isOpen_Ioo.eventually_mem ht] with u hu ht'
    exact (congrArg (cis (φ u)*·) hu).trans (h.values _ ht')
  have hl : DifferentiableAt ℂ (inverseTrace T) (cis (φ t)) := differentiableAt_id.mul hT.diff
  have hs := radial_potential hT.diff.continuousAt (circle_norm (φ t))
    (by rw [hm.self_of_nhds,circle_norm]) (radial_log_match hd hc hl hm)
  refine hs.congr' ?_
  have hr := (radius_limit (circle_norm (φ t))).mono_right (nhdsWithin_mono _
    (show unitDisk⊆closedBall 0 1 from ball_subset_closedBall))
  filter_upwards [hr.eventually he] with r hr'
  rw [potential,potential,hr']

end
end StructureCompetition.BinaryForms
