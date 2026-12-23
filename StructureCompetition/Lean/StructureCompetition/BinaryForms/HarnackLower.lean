module

public import StructureCompetition.BinaryForms.ModeCircle

/-! A lower Harnack estimate on the open unit disk from the Poisson formula on smaller circles. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open Metric InnerProductSpace
variable {u : ℂ → ℝ} {w : ℂ} {ρ : ℝ}

theorem poisson_floor (hw : ‖w‖<ρ) (z : ℂ) (hz : z∈sphere 0 ρ) :
    (ρ-‖w‖)/(ρ+‖w‖)≤poissonKernel 0 w z := by
  rw [mem_sphere,dist_zero_right] at hz
  have hn : z-w≠0 := sub_ne_zero.mpr (ne_of_apply_ne norm (hz.trans_ne hw.ne'))
  have hp := (norm_nonneg _).trans_lt hw
  rw [poissonKernel_def,sub_zero,sub_zero,hz]
  have hs : ‖z-w‖≤ρ+‖w‖ := by rw [←hz];exact norm_sub_le _ _
  have hh := div_le_div_of_nonneg_left
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hw.le 2))
    (sq_pos_of_pos (norm_pos_iff.mpr hn)) (pow_le_pow_left₀ (norm_nonneg _) hs 2)
  apply le_trans _ hh
  exact le_of_eq (by rw [sq_sub_sq,sq];field_simp)

theorem harnack_inner (h : HarmonicOnNhd u (closedBall 0 ρ))
    (hu : ∀ z∈sphere 0 ρ, 0≤u z) (hw : ‖w‖<ρ) :
    (ρ-‖w‖)/(ρ+‖w‖)*u 0≤u w := by
  have hp := (norm_nonneg _).trans_lt hw
  have hc := h.continuousOn.mono sphere_subset_closedBall
  have hs : CircleIntegrable u 0 ρ :=
    ContinuousOn.circleIntegrable' (by rw [abs_of_pos hp];exact hc)
  have ht : CircleIntegrable (poissonKernel 0 w • u) 0 ρ := by
    apply ContinuousOn.circleIntegrable'
    rw [abs_of_pos hp]
    refine ContinuousOn.smul ?_ hc
    rw [show poissonKernel 0 w=(fun z => (‖z‖^2-‖w‖^2)/‖z-w‖^2) by
      funext z
      rw [poissonKernel_def,sub_zero,sub_zero]]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun z hz => ?_)
    rw [mem_sphere,dist_zero_right] at hz
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
      (ne_of_apply_ne norm (hz.trans_ne hw.ne'))))
  have hm := Real.circleAverage_mono (hs.const_smul (a := (ρ-‖w‖)/(ρ+‖w‖))) ht
    (fun z hz => by
      rw [abs_of_pos hp] at hz
      exact mul_le_mul_of_nonneg_right (poisson_floor hw z hz) (hu z hz))
  have he : circleAverage u 0 ρ=u 0 := InnerProductSpace.HarmonicOnNhd.circleAverage_eq
    (by rw [abs_of_pos hp];exact h)
  rwa [Real.circleAverage_smul,he,smul_eq_mul,h.circleAverage_poissonKernel_smul
    (show w∈ball 0 ρ by rw [mem_ball,dist_zero_right];exact hw)] at hm

theorem harnack_disk (h : HarmonicOnNhd u unitDisk)
    (hu : ∀ z∈unitDisk, 0≤u z) (hw : w∈unitDisk) :
    (1-‖w‖)/(1+‖w‖)*u 0≤u w := by
  have ht : ContinuousAt (fun ρ : ℝ => (ρ-‖w‖)/(ρ+‖w‖)*u 0) 1 := by
    fun_prop (disch := positivity)
  apply le_of_tendsto (ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1)))
  filter_upwards [Ioo_mem_nhdsLT (mem_disk.mp hw)] with ρ hρ
  have hs : closedBall (0:ℂ) ρ⊆unitDisk := closedBall_subset_ball hρ.2
  exact harnack_inner (h.mono hs) (fun _ hz => hu _ (hs (sphere_subset_closedBall hz))) hρ.1

end
end StructureCompetition.BinaryForms
