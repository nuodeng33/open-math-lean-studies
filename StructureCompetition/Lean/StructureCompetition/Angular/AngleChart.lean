module

public import StructureCompetition.Angular.OpenDirections

/-! A local branch of the argument at any prescribed positive ray, with exact value at its centre. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {z : ℂ} {r t : ℝ}

def angleAt (t : ℝ) (z : ℂ) := t+(z/ray t).arg

theorem angle_directed (t : ℝ) (z : ℂ) : directed z (angleAt t z) := by
  have hv : directed (z/ray t) (z/ray t).arg := (ray_arg _).symm
  have he := (directed_ray t).mul hv
  rw [mul_div_cancel₀ _ (ray_ne _)] at he
  exact he

theorem on_ray_div (t r : ℝ) : (r • ray t)/ray t=(r:ℂ) := by
  rw [Complex.real_smul,mul_div_cancel_right₀ _ (ray_ne _)]

theorem angle_eq (hr : 0<r) (t : ℝ) : angleAt t (r • ray t)=t := by
  rw [angleAt,on_ray_div,Complex.arg_ofReal_of_nonneg hr.le,add_zero]

theorem angle_at (hr : 0<r) (t : ℝ) : ContinuousAt (angleAt t) (r • ray t) := by
  have hs : (r • ray t)/ray t∈Complex.slitPlane := by
    rw [on_ray_div,Complex.mem_slitPlane_iff,Complex.ofReal_re]
    exact .inl hr
  have hd : ContinuousAt (fun z => z/ray t) (r • ray t) := by fun_prop
  exact continuousAt_const.add ((Complex.continuousAt_arg hs).comp (f := fun z => z/ray t) hd)

theorem directed.angle_eq (h : directed z t) (hn : z≠0) : angleAt t z=t := by
  rw [show z=‖z‖ • ray t from h,Angular.angle_eq (norm_pos_iff.mpr hn)]

theorem directed.angle_at (h : directed z t) (hn : z≠0) : ContinuousAt (angleAt t) z := by
  rw [show z=‖z‖ • ray t from h]
  exact Angular.angle_at (norm_pos_iff.mpr hn) t

theorem positive_directed (hr : 0<r) (t : ℝ) : directed (r • ray t) t :=
  (directed_ray t).scale hr.le

theorem ray_scale_ne (hr : 0<r) (t : ℝ) : r • ray t≠0 :=
  smul_ne_zero hr.ne' (ray_ne t)

theorem ray_scale_norm (hr : 0≤r) (t : ℝ) : ‖r • ray t‖=r := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,ray_norm,mul_one]

end
end StructureCompetition.Angular
