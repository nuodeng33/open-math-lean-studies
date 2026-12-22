module

public import StructureCompetition.PencilSelection.Price
public import StructureCompetition.PencilSelection.GenuineGuard

/-!
# One trial bounds the seventh-gate error including a terminal readout

PAIR-OBSTRUCTION.md (8). The target error is measured against
ordinary seven-product outputs. The feasible example supplies a
nonzero output whose real cone contains zero in its closure.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

theorem genuine_ordinary : OrdinaryOutput (genuineF*genuineG) := by
  have hc := square_centered (P := genuinePrefix) genuine_square.1
  have ho := genuine_guards.ordinary genuine_standard hc genuine_joint
  exact ⟨genuineF,genuineG,0,1,0,genuine_standard,hc,ho,Submodule.zero_mem _,one_ne_zero,
    by simp⟩

theorem ordinary_nonempty : ordinaryImage.Nonempty :=
  ⟨_,_,genuine_ordinary,rfl⟩

theorem zero_near_ordinary : (0 : Ambient) ∈ closure ordinaryImage := by
  let u := genuineF*genuineG
  have ht : Tendsto (fun a : ℝ => a • coefficients u) (𝓝[≠] 0) (𝓝 (0 : Ambient)) := by
    have he : Continuous (fun a : ℝ => a • coefficients u) := by fun_prop
    simpa using he.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ) (a := (0:ℝ)))
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact ⟨C a*u,genuine_ordinary.scale ha,by rw [← smul_eq_C_mul,map_smul]⟩

theorem ordinary_dist_zero (u : Ambient) : Metric.infDist u ordinaryImage ≤ ‖u‖ := by
  rw [← Metric.infDist_closure,← dist_zero_right u]
  exact Metric.infDist_le_dist_of_mem zero_near_ordinary

theorem usable_response {y : TrialSpace} (hy : y ∈ jointImage)
    (hu : Usable (upper y) (lower y)) (z : Ambient) :
    applyResponse (response y) z ∈ ordinaryImage := by
  obtain ⟨p,q,hp,rfl⟩ := hy
  have he : upper (packed p q) = p := upper_packed (hp.1.trans (by decide)) _
  have hg : lower (packed p q) = q := lower_packed (hp.2.1.trans (by decide)) _
  change Usable (upper (packed p q)) (lower (packed p q)) at hu
  rw [he,hg] at hu
  exact ⟨_,hp.ordinary_output hu (unpack z),
    by rw [response_eq]; change _ = coefficients (trialProduct (upper (packed p q))
        (lower (packed p q)) + trialRetraction (upper (packed p q)) (lower (packed p q)) (unpack z))
       rw [he,hg]⟩

variable {x y : TrialSpace} {c : ℝ}

theorem ComparisonCost.trial (h : ComparisonCost x c) (hy : y ∈ jointImage) (z : Ambient) :
    Metric.infDist (applyResponse (response x) z) ordinaryImage ≤
      (1+65*‖z‖)*(c*dist x y) := by
  rcases h.2 y with he|⟨hu,he⟩
  · exact (ordinary_dist_zero _).trans ((response_norm _ _).trans
      (mul_le_mul_of_nonneg_left he (by positivity)))
  exact (Metric.infDist_le_dist_of_mem (usable_response hy hu z)).trans
    ((response_dist _ _ _).trans (mul_le_mul_of_nonneg_left he (by positivity)))

end
end StructureCompetition.PencilSelection
