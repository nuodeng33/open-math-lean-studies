module

public import TiltDensity

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Tilt
open Trials Metric

def center : E := (-1/((3 : ℕ) : ℝ):ℝ) • (yray:E)
def disk : Set E := ball center (1/24)

theorem mem_disk {z : E} (hz : z ∈ disk) : ‖z-center‖ < 1/24 := by
  simpa only [disk,mem_ball,dist_eq_norm] using hz

theorem disk_norm {z : E} (hz : z ∈ disk) : ‖z‖ ≤ 3/8 := by
  have h := norm_add_le (z-center) center
  rw [sub_add_cancel,show ‖center‖ = 1/3 by norm_num [center,norm_smul]] at h
  linarith [mem_disk hz]

theorem disk_mass (hv : 0 < (v:ℝ)) :
    Real.exp (-9/(128*v))/(1152*v) ≤
      ∫ z, disk.indicator (fun _ => (1:ℝ)) (Ξ z) ∂iid 2 v := by
  rw [density (by exact_mod_cast hv.ne')]
  have he : (fun y : E => pdf v ‖y‖ * disk.indicator (fun _ => (1:ℝ)) y) =
      disk.indicator (fun y => pdf v ‖y‖) := by
    funext y
    by_cases hy : y ∈ disk <;> simp [hy]
  rw [he,integral_indicator (show MeasurableSet disk from measurableSet_ball)]
  have hi : IntegrableOn (fun y : E => pdf v ‖y‖) disk volume := by
    have h : Continuous (fun y : E => pdf v ‖y‖) := by unfold pdf; fun_prop
    exact h.continuousOn.integrableOn_compact (isCompact_closedBall center (1/24)) |>.mono_set
      ball_subset_closedBall
  have hL := setIntegral_mono_on (f:=fun _ => pdf v (3/8))
    (integrableOn_const ((show volume (ball center (1/24)) < ⊤ from measure_ball_lt_top).ne)) hi (show MeasurableSet disk from measurableSet_ball)
    (fun z hz => by
      have h : -(3/8:ℝ)^2/(2*v) ≤ -‖z‖^2/(2*v) :=
        div_le_div_of_nonneg_right (by nlinarith [norm_nonneg z, disk_norm hz]) (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by positivity))
  rw [setIntegral_const,smul_eq_mul] at hL
  refine Eq.trans_le ?_ hL
  rw [Measure.real_def,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_ofReal Real.pi_pos.le,
    pdf,show (-(3/8:ℝ)^2/(2*v)) = -9/(128*v) by ring]
  have hπ := Real.pi_pos
  field_simp
  <;> ring

#print axioms disk_mass
end Tilt
end Dictionary
