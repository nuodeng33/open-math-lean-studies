module

public import StructureCompetition.BinaryForms.WindowValue

/-! Use the complex plane as the real Euclidean plane, with orthogonal projections and a homogeneous extension. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {a t : ℝ} {z : ℂ}

def planeForm (d : ℕ) (P : ℝ[X]) (z : ℂ) := hom d P z.re z.im

def coordAt (t : ℝ) (z : ℂ) := (z*cis (-t)).re

theorem coordAt_cis (s t : ℝ) : coordAt t (cis s)=cos (s-t) := by
  rw [coordAt,←cis_add,←sub_eq_add_neg,cis_real]

theorem coordAt_bound (t : ℝ) (z : ℂ) : |coordAt t z|≤‖z‖ := by
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,circle_norm,mul_one])

theorem coordAt_add (t : ℝ) (z w : ℂ) : coordAt t (z+w)=coordAt t z+coordAt t w := by
  rw [coordAt,coordAt,coordAt,add_mul,Complex.add_re]

theorem coordAt_sub (t : ℝ) (z w : ℂ) : coordAt t (z-w)=coordAt t z-coordAt t w := by
  rw [coordAt,coordAt,coordAt,sub_mul,Complex.sub_re]

theorem coordAt_scale (t a : ℝ) (z : ℂ) : coordAt t (a • z)=a*coordAt t z := by
  rw [coordAt,coordAt,Complex.real_smul,mul_assoc,Complex.re_ofReal_mul]

theorem coordAt_formula (t : ℝ) (z : ℂ) : coordAt t z=cos t*z.re+sin t*z.im := by
  rw [coordAt,Complex.mul_re,cis_real,show (cis (-t)).im=sin (-t) from
    Complex.exp_ofReal_mul_I_im _,Real.sin_neg,Real.cos_neg]
  ring

theorem cis_im (t : ℝ) : (cis t).im=sin t := Complex.exp_ofReal_mul_I_im t

theorem plane_eval (d : ℕ) (P : ℝ[X]) (a t : ℝ) :
    planeForm d P (radiusPoint (cis t) a)=a^d*traceForm d P t := by
  rw [planeForm,radiusPoint,Complex.re_ofReal_mul,Complex.im_ofReal_mul,cis_real,cis_im,
    hom_scale,traceForm]

theorem polar_around (z : ℂ) (t : ℝ) :
    z=radiusPoint (cis (t+(z/cis t).arg)) ‖z‖ := by
  have hv : ‖z/cis t‖=‖z‖ := by rw [norm_div,circle_norm,div_one]
  have he : ↑‖z/cis t‖*cis (z/cis t).arg=z/cis t := Complex.norm_mul_exp_arg_mul_I _
  rw [hv] at he
  rw [radiusPoint,cis_add,mul_left_comm,he,mul_div_cancel₀ _ (cis_ne _)]

end
end StructureCompetition.BinaryForms
