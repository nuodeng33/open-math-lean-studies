module

public import StructureCompetition.BinaryForms.PairedPoisson

/-! Poisson representation at each antipodal pair on every strictly smaller integration circle. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open Metric InnerProductSpace

variable {d : ℕ} {H : ℂ[X]} {w : ℂ} {B : ℂ → ℂ} {ρ : ℝ}

def pairReading (B : ℂ → ℂ) (w : ℂ) :=
  (1/2:ℝ) • (poissonKernel 0 w • potential B+poissonKernel 0 (-w) • potential B)

theorem pair_reading_value (B : ℂ → ℂ) {r ρ : ℝ} (hr : 0<r) (hρ : r<ρ) (γ t : ℝ) :
    pairReading B (radiusPoint (cis t) r) (radiusPoint (cis γ) ρ)=
      angleKernel ρ r (centerDist γ t)*potential B (radiusPoint (cis γ) ρ) := by
  rw [←angle_kernel_identity hr hρ γ t]
  simp only [pairReading,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Pi.mul_apply]
  ring

theorem RatioBranch.poisson_integrable (h : RatioBranch d H B)
    (hw : ‖w‖<ρ) (hρ : ρ<1) :
    CircleIntegrable (poissonKernel 0 w • potential B) 0 ρ := by
  have hp := (norm_nonneg _).trans_lt hw
  apply ContinuousOn.circleIntegrable'
  rw [abs_of_pos hp]
  refine ContinuousOn.smul ?_ ((h.harmonic hρ).continuousOn.mono sphere_subset_closedBall)
  have hn (z) (hz : z∈sphere (0:ℂ) ρ) : ‖z-w‖^2≠0 := by
    rw [mem_sphere,dist_zero_right] at hz
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
      (ne_of_apply_ne norm (hz.trans_ne hw.ne'))))
  rw [show poissonKernel 0 w=(fun z => (‖z‖^2-‖w‖^2)/‖z-w‖^2) by
    funext z
    rw [poissonKernel_def,sub_zero,sub_zero]]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) hn

theorem RatioBranch.pair_integrable (h : RatioBranch d H B)
    (hw : ‖w‖<ρ) (hρ : ρ<1) : CircleIntegrable (pairReading B w) 0 ρ :=
  ((h.poisson_integrable hw hρ).add
    (h.poisson_integrable (show ‖-w‖<ρ by rw [norm_neg];exact hw) hρ)).const_smul

theorem RatioBranch.pair_mean (h : RatioBranch d H B)
    (hw : ‖w‖<ρ) (hρ : ρ<1) :
    circleAverage (pairReading B w) 0 ρ=potential B w := by
  have hv : ‖-w‖<ρ := by rw [norm_neg];exact hw
  have hz : w∈ball (0:ℂ) ρ := mem_ball.mpr (by rw [dist_zero_right];exact hw)
  have hz' : -w∈ball (0:ℂ) ρ := mem_ball.mpr (by rw [dist_zero_right];exact hv)
  rw [pairReading,circleAverage_smul,circleAverage_add (h.poisson_integrable hw hρ)
      (h.poisson_integrable hv hρ),
    (h.harmonic hρ).circleAverage_poissonKernel_smul hz,
    (h.harmonic hρ).circleAverage_poissonKernel_smul hz',
    h.potential_even (mem_disk.mpr (hw.trans hρ)),smul_eq_mul]
  ring

end
end StructureCompetition.BinaryForms
