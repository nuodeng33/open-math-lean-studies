module

public import StructureCompetition.BinaryForms.RankedKernel

/-! The antipodal Poisson kernel expressed as an increasing function of distance from the perpendicular. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open InnerProductSpace ComplexConjugate

variable {r ρ x y : ℝ}

def angleKernel (ρ r x : ℝ) :=
  (ρ^4-r^4)/((ρ^2-r^2)^2+(2*ρ*r*cos x)^2)

theorem kernel_positive (hr : 0<r) (hρ : r<ρ) (x : ℝ) :
    0<(ρ^2-r^2)^2+(2*ρ*r*cos x)^2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr
    (pow_lt_pow_left₀ hρ hr.le (by decide : 2≠0)))) (sq_nonneg _)

theorem kernel_nonneg (hr : 0<r) (hρ : r<ρ) (x : ℝ) : 0≤angleKernel ρ r x :=
  div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hr.le hρ.le _)) (kernel_positive hr hρ _).le

theorem kernel_mono (hr : 0<r) (hρ : r<ρ) : MonotoneOn (angleKernel ρ r) (Icc 0 (π/2)) := by
  intro x hx y hy he
  apply div_le_div_of_nonneg_left (sub_nonneg.mpr (pow_le_pow_left₀ hr.le hρ.le _))
    (kernel_positive hr hρ _)
  apply add_le_add_right
  have hp := hr.trans hρ
  have hm := cos_le_cos_of_nonneg_of_le_pi hx.1 (hy.2.trans (by linarith only [pi_pos])) he
  have hn := cos_nonneg_of_mem_Icc (show y∈Icc (-(π/2)) (π/2) from
    ⟨(neg_nonpos.mpr (by positivity)).trans hy.1,hy.2⟩)
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hm (by positivity)) _

theorem radius_inner (ρ r γ t : ℝ) :
    RCLike.re (inner ℂ (radiusPoint (cis γ) ρ) (radiusPoint (cis t) r))=
      ρ*r*cos (t-γ) := by
  rw [RCLike.inner_apply,RCLike.re_to_complex,radiusPoint,radiusPoint,map_mul,
    Complex.conj_ofReal,conj_cis,show (r:ℂ)*cis t*(ρ*cis (-γ))=(ρ:ℂ)*r*(cis t*cis (-γ)) by ring,
    ←cis_add,←sub_eq_add_neg,←Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,cis_real]

theorem angle_kernel_identity (hr : 0<r) (hρ : r<ρ) (γ t : ℝ) :
    let z := radiusPoint (cis γ) ρ
    let w := radiusPoint (cis t) r
    (poissonKernel 0 w z+poissonKernel 0 (-w) z)/2=angleKernel ρ r (centerDist γ t) := by
  have hu := radius_norm _ (circle_norm γ) (hr.trans hρ)
  have hv := radius_norm _ (circle_norm t) hr
  let z := radiusPoint (cis γ) ρ
  let w := radiusPoint (cis t) r
  have h₁ : ‖z-w‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (ne_of_apply_ne norm (hu.trans_ne (hρ.ne'.trans_eq hv.symm)))))
  have h₂ : ‖z+w‖^2≠0 := by
    rw [←sub_neg_eq_add]
    apply pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne_of_apply_ne norm ?_)))
    rw [norm_neg]
    exact hu.trans_ne (hρ.ne'.trans_eq hv.symm)
  have hh : ‖z-w‖^2*‖z+w‖^2=(ρ^2-r^2)^2+(2*ρ*r*cos (centerDist γ t))^2 := by
    unfold z w
    rw [norm_sub_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),hu,hv,radius_inner,
      ←centered_sine,mul_pow,sq_abs]
    linear_combination -4*ρ^2*r^2*(sin_sq_add_cos_sq (t-γ))
  have he : ‖z-w‖^2+‖z+w‖^2=2*(ρ^2+r^2) := by
    unfold z w
    rw [norm_sub_sq_real,norm_add_sq_real,hu,hv]
    ring
  change (poissonKernel 0 w z+poissonKernel 0 (-w) z)/2=_
  rw [poissonKernel_def,poissonKernel_def,sub_zero,sub_zero,sub_zero,norm_neg,
    sub_neg_eq_add,angleKernel,←hh,show ‖z‖=ρ from hu,show ‖w‖=r from hv]
  have h₃ : ‖z-w‖≠0 := fun hz => h₁ (by rw [hz]; norm_num)
  have h₄ : ‖z+w‖≠0 := fun hz => h₂ (by rw [hz]; norm_num)
  field_simp
  linear_combination (ρ^2-r^2)*he

end
end StructureCompetition.BinaryForms
