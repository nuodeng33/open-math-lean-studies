module

public import StructureCompetition.BinaryForms.ChebDerivative

/-! The positive definite quadratic factor of 1−P² and the resulting pointwise derivative bound. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {a b : ℝ}

def extraRadius (d : ℕ) (b : ℝ) := (1-b^2)/((d:ℝ)^2*b^2)

def chebQuadratic (d : ℕ) (b s : ℝ) :=
  ((d:ℝ)^2)⁻¹ • (transverse s)^2+extraRadius d b • radial 1

theorem extra_positive (hd : 0<d) (hp : 0<b) (hb : b<1) : 0<extraRadius d b := by
  have hh := pow_lt_one₀ hp.le hb (show 2≠0 by decide)
  exact div_pos (sub_pos.mpr hh) (by positivity)

theorem cheb_quadratic_form (d : ℕ) (b s : ℝ) : Form 2 (chebQuadratic d b s) :=
  (((axis_form 1 (s+π/2)).pow 2).scale _).add ((radial_form 1).scale _)

theorem cheb_quadratic_value (d : ℕ) (b s t : ℝ) :
    traceForm 2 (chebQuadratic d b s) t=sin (t-s)^2/(d:ℝ)^2+extraRadius d b := by
  have ht : Form 1 (transverse s) := axis_form _ _
  rw [chebQuadratic,trace_add,trace_scale,trace_scale,radial_trace 1 t,mul_one,sq (transverse s),
    trace_mul ht ht t,transverse_value,←sq,div_eq_inv_mul]

theorem cheb_quadratic_positive (hd : 0<d) (hp : 0<b) (hb : b<1) (s t : ℝ) :
    0<traceForm 2 (chebQuadratic d b s) t := by
  rw [cheb_quadratic_value]
  exact add_pos_of_nonneg_of_pos (by positivity) (extra_positive hd hp hb)

theorem cheb_defect (hd : 0<d) (ha : |a|=1) (hp : 0<b) (hb : b<1) (s t : ℝ) :
    1-traceForm d (a • cheb d b s) t^2 =
      traceForm (d-1) (chebQuotient d a b s) t^2 * traceForm 2 (chebQuadratic d b s) t := by
  have hv : |b|<1 := (abs_of_pos hp).trans_lt hb
  obtain ⟨hl,hr⟩ := inside_argument hv s t
  rw [trace_scale,mul_pow,signed_square ha,one_mul,cheb_trace d hv.le,←sin_sq,
    ←chebU_trace hd hv.le,mul_pow,sin_sq,cos_arccos hl.le hr.le,
    cheb_quadratic_value,extraRadius,chebQuotient,
    trace_scale,mul_pow b,mul_pow,neg_sq,mul_pow,mul_pow,signed_square ha,sin_sq]
  field_simp
  ring

end
end StructureCompetition.BinaryForms
