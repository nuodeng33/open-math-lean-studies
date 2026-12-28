module

public import StructureCompetition.Angular.AngularLift

/-! All continuous arguments differ by a constant whole turn and have the same signed turn count. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {s t : ℝ} {f : ℂ → ℂ} {z : ℂ} {φ ψ : ℝ → ℝ} {μ ν : ℤ} {d : ℕ}

theorem directed.eq (hs : directed z s) (ht : directed z t) (hz : z≠0) : ray s=ray t :=
  (smul_right_inj (norm_ne_zero_iff.mpr hz)).mp (Eq.trans (Eq.symm hs) ht)

theorem constant_ray (hc : Continuous φ) (hv : ∀ t, ray (φ t)=1) : IsLocallyConstant φ := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [hc.continuousAt (Metric.ball_mem_nhds (φ x) (by positivity : 0<2*π))]
    with y hy
  have he : dist (φ y) (φ x)<2*π := hy
  rw [Real.dist_eq] at he
  exact ray_period_inj ((hv y).trans (hv x).symm) he

theorem Lift.shift (h : Lift f φ ν) (hc : Continuous ψ)
    (hv : ∀ t, directed (f (ray t)) (ψ t)) :
    ∃ j : ℤ, ∀ t, ψ t=φ t+j*(2*π) := by
  have hh (t : ℝ) := (hv t).eq (h.value t) (h.regular t)
  have he : IsLocallyConstant (fun t => ψ t-φ t) := by
    apply constant_ray (hc.sub h.continuous)
    intro t
    apply mul_right_cancel₀ (ray_ne (φ t))
    rw [←ray_add,Pi.sub_apply,sub_add_cancel,one_mul,hh]
  obtain ⟨j,hj⟩ := ray_eq_iff.mp (hh 0)
  exact ⟨j,fun t => by linarith only [hj,he.apply_eq_of_preconnectedSpace t 0]⟩

theorem Lift.unique (h : Lift f φ ν) (k : Lift f ψ μ) : μ=ν := by
  obtain ⟨j,hj⟩ := h.shift k.continuous k.value
  have hh := hj (0+π)
  rw [k.half,h.half,hj] at hh
  have he : (μ:ℝ)*π=ν*π := by linarith only [hh]
  exact_mod_cast mul_right_cancel₀ pi_pos.ne' he

theorem Lift.counts (h : Lift f φ ν) (hf : Planar d f) :
    ∃ p q : ℕ, (p-q:ℤ)=ν ∧ TurnCounts d p q φ := by
  obtain ⟨ψ,p,q,hc,hk⟩ := hf.lift h.regular
  obtain ⟨j,hj⟩ := hk.shift h.continuous h.value
  refine ⟨p,q,h.unique hk,?_⟩
  rw [show φ=fun t => j*(2*π)+ψ t by funext t;rw [hj,add_comm]]
  exact hc.add_const _

end
end StructureCompetition.Angular
