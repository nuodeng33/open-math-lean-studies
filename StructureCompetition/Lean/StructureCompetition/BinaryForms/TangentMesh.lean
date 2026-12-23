module

public import StructureCompetition.BinaryForms.KernelLimits

/-! Telescope the lower kernel bound by the tangent derivative on each mesh interval. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open Metric

variable {d D M j : ℕ} {H : ℂ[X]} {B : ℂ → ℂ} {r x y : ℝ}

theorem RatioBranch.nonneg_center (h : RatioBranch d H B) : 0≤potential B 0 := by
  rw [←h.average (by norm_num : (0:ℝ)<1/2) (by norm_num)]
  apply Real.circleAverage_nonneg_of_nonneg
  intro z hz
  rw [mem_sphere,dist_zero_right,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hz
  exact h.nonnegative (mem_disk.mpr (by rw [hz];norm_num))
    (norm_pos_iff.mp (by rw [hz];norm_num))

theorem cos_positive (hx : 0≤x) (hy : x<π/2) : 0<cos x :=
  cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (by positivity)).trans_le hx,hy⟩

theorem tangent_segment (hx : 0≤x) (hxy : x<y) (hy : y<π/2) :
    tan y-tan x≤(y-x)*(1/cos y^2) := by
  have hd (u) (hu : u∈Icc x y) := hasDerivAt_tan (cos_positive
    (hx.trans hu.1) (hu.2.trans_lt hy)).ne'
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope tan (fun u => 1/cos u^2)
    hxy (fun _ hz => (hd _ hz).continuousAt.continuousWithinAt)
    (fun _ hz => hd _ (Ioo_subset_Icc_self hz))
  have hv := cos_positive (hx.trans hxy.le) hy
  have hm := cos_le_cos_of_nonneg_of_le_pi (hx.trans hu.1.le)
    (hy.le.trans (by linarith only [pi_pos])) hu.2.le
  rw [mul_comm,←div_le_iff₀ (sub_pos.mpr hxy),←he]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ hv.le hm _)

theorem tangent_mesh (hd : 0<D) (hm : M≤D) :
    tan (((M-2:ℕ):ℝ)*step (2*D))≤step (2*D)*meshSum D M (fun x => 1/cos x^2) := by
  let f (j : ℕ) := tan ((j:ℝ)*step (2*D))
  have he (j) (hj : j∈Finset.range (M-2)) :
      f (j+1)-f j≤step (2*D)*(1/cos ((j+1:ℝ)*step (2*D))^2) := by
    have hv := step_positive (show 0<2*D by omega)
    have hl := tangent_segment (by positivity : 0≤(j:ℝ)*step (2*D))
      (by linarith only [hv] : (j:ℝ)*step (2*D)<(j+1:ℝ)*step (2*D)) (mesh_angle hd hm hj).2
    rw [show (j+1:ℝ)*step (2*D)-j*step (2*D)=step (2*D) by ring] at hl
    unfold f
    rwa [Nat.cast_add,Nat.cast_one]
  have hh := Finset.sum_le_sum he
  rw [Finset.sum_range_sub,show f 0=0 by simp [f,tan_zero],sub_zero,←Finset.mul_sum] at hh
  exact hh

end
end StructureCompetition.BinaryForms
