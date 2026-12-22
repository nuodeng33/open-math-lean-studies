module

public import StructureCompetition.BinaryForms.TopTest
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A monotone real interpolation of cos(π/d)^d and its sharp value at degree six. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {x u : ℝ} {d : ℕ}

theorem log_cos_positive (hu : u∈Ioo 0 (π/2)) :
    0<log (cos u)+u*sin u/cos u := by
  have ha := cos_pos_of_mem_Ioo (show u∈Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [hu.1,pi_pos],hu.2⟩)
  have hb := sin_pos_of_pos_of_lt_pi hu.1 (by linarith only [hu.2,pi_pos])
  have hc := (cos_lt_cos_of_nonneg_of_le_pi le_rfl
    (by linarith only [hu.2,pi_pos] : u≤π) hu.1).trans_eq cos_zero
  have hv : sin u≤u := by
    simpa only [abs_of_pos hu.1,abs_of_pos hb] using (abs_sin_le_abs (x := u))
  have h := mul_le_mul_of_nonneg_right (one_sub_inv_le_log_of_pos ha) ha.le
  rw [sub_mul,inv_mul_cancel₀ ha.ne'] at h
  apply pos_of_mul_pos_left _ ha.le
  rw [add_mul,div_mul_cancel₀ _ ha.ne']
  linarith only [h,mul_le_mul_of_nonneg_right hv hb.le,mul_lt_mul_of_pos_left hc ha,
    cos_sq_add_sin_sq u]

theorem degree_angle (hx : 2<x) : π/x∈Ioo 0 (π/2) :=
  ⟨by positivity,div_lt_div_of_pos_left pi_pos (by norm_num) hx⟩

theorem degree_cos_pos (hx : 2<x) : 0<cos (π/x) :=
  cos_pos_of_mem_Ioo ⟨by linarith only [(degree_angle hx).1,pi_pos],(degree_angle hx).2⟩

theorem log_cos_increasing : StrictMonoOn (fun x : ℝ => x*log (cos (π/x))) (Ioi 2) := by
  have diff (x : ℝ) (hx : x∈Ioi (2:ℝ)) :
      HasDerivAt (fun x : ℝ => x*log (cos (π/x)))
        (log (cos (π/x)) + (π/x)*sin (π/x)/cos (π/x)) x := by
    have hp : 0<x := zero_lt_two.trans hx
    have h := (hasDerivAt_const x π).div (hasDerivAt_id' x) hp.ne'
    have hc := degree_cos_pos hx
    convert (hasDerivAt_id' x).mul (h.cos.log hc.ne') using 1
    simp only [Pi.div_apply]
    field_simp
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun x hx => (diff x hx).continuousAt.continuousWithinAt
  intro x hx
  rw [(diff x (interior_subset hx)).deriv]
  exact log_cos_positive (degree_angle (interior_subset hx))

theorem six_cosine (hd : 6≤d) : (27:ℝ)/64≤cos (step d)^d := by
  have hh : 2<(d:ℝ) := by exact_mod_cast (by omega : 2<d)
  have he : cos (step 6)^6=(27:ℝ)/64 := by
    norm_num [step,cos_pi_div_six]
    rw [show (6:ℕ)=2*3 by decide,pow_mul,div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [←he,←Real.log_le_log_iff (pow_pos (cos_step_pos (by decide : 3≤6)) _)
    (pow_pos (cos_step_pos (by omega : 3≤d)) _),Real.log_pow,Real.log_pow]
  exact log_cos_increasing.monotoneOn (by norm_num : ((6:ℕ):ℝ)∈Ioi (2:ℝ)) hh
    (Nat.cast_le.mpr hd)

end
end StructureCompetition.BinaryForms
