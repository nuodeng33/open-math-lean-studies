module

public import StructureCompetition.Angular.SixPhase

/-! The sign of the imaginary coordinate separates the two half-circles swept on the first quadrant. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {η t : ℝ} {φ : ℝ → ℝ} {ν : ℤ} {z : ℂ}

theorem directed.im (h : directed z t) : z.im=‖z‖*sin t := by
  conv_lhs => rw [show z=‖z‖ • ray t from h]
  rw [Complex.real_smul,Complex.im_ofReal_mul,ray_im]

theorem directed.re (h : directed z t) : z.re=‖z‖*cos t := by
  conv_lhs => rw [show z=‖z‖ • ray t from h]
  rw [Complex.real_smul,Complex.re_ofReal_mul,ray_re]

theorem six_factor (η t : ℝ) :
    (sextic η (ray t)).im=η*cos t^2*sin t^2*cos (2*t) := by
  rw [sextic_imag,sixImag,ray_re,ray_im,cos_two_mul]
  linear_combination -η*cos t^2*sin t^2*(sin_sq_add_cos_sq t)

theorem six_signs (hη : 0<η) (h : Lift (sextic η) φ ν) (ht : t∈Ioo 0 (π/2)) :
    (t<π/4 → 0<sin (φ t)) ∧ (π/4<t → sin (φ t)<0) := by
  have hp := norm_pos_iff.mpr (h.regular t)
  have hv : 0<cos t := cos_pos_of_mem_Ioo ⟨by linarith only [ht.1,pi_pos],ht.2⟩
  have hu : 0<sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith only [ht.2,pi_pos])
  have he := (h.value t).im
  rw [six_factor] at he
  have hm : 0<η*cos t^2*sin t^2 := by positivity
  constructor
  · intro hl
    have hh := cos_pos_of_mem_Ioo (show 2*t∈Ioo (-(π/2)) (π/2) from
      ⟨by linarith only [ht.1,pi_pos],by linarith only [hl]⟩)
    exact pos_of_mul_pos_right ((mul_pos hm hh).trans_eq he) hp.le
  intro hl
  have hh : cos (2*t)<0 := by
    have hi := cos_pos_of_mem_Ioo (show π-2*t∈Ioo (-(π/2)) (π/2) from
      ⟨by linarith only [ht.2,pi_pos],by linarith only [hl]⟩)
    rwa [cos_pi_sub,neg_pos] at hi
  exact neg_of_mul_neg_right (he.symm.trans_lt (mul_neg_of_pos_of_neg hm hh)) hp.le

theorem six_diagonal (η : ℝ) :
    (sextic η (ray (π/4))).im=0 ∧ (sextic η (ray (π/4))).re<0 := by
  rw [six_factor,show 2*(π/4)=π/2 by ring,cos_pi_div_two,mul_zero,sextic_real,
    ray_re,ray_im,cos_pi_div_four,sin_pi_div_four]
  have hp : 0<Real.sqrt 2/2 := by positivity
  refine ⟨rfl,?_⟩
  rw [sixReal]
  linarith only [pow_pos hp 6]

end
end StructureCompetition.Angular
