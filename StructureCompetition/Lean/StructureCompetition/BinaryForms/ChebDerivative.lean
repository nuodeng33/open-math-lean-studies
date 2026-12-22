module

public import StructureCompetition.BinaryForms.SecondKind

/-! The derivative factors as the transverse coordinate times a form of degree d−1. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {b : ℝ}

def transverse (s : ℝ) := axis 1 (s+π/2)

def chebQuotient (d : ℕ) (a b s : ℝ) :=
  (-(a*d*b)) • chebU (d-1) b s

theorem transverse_value (s t : ℝ) : traceForm 1 (transverse s) t=sin (t-s) := by
  rw [transverse,axis_value,pow_one,←sub_sub,cos_sub_pi_div_two]

theorem cheb_derivative (hd : 0<d) (hb : |b|<1) (a s t : ℝ) :
    traceForm d (rotor d (a • cheb d b s)) t =
      sin (t-s)*traceForm (d-1) (chebQuotient d a b s) t := by
  let u := arccos (b*cos (t-s))
  obtain ⟨hl,hr⟩ := inside_argument hb s t
  have hu : 0<sin u := sin_pos_of_pos_of_lt_pi (arccos_pos.mpr hr) (arccos_lt_pi.mpr hl)
  have hg : HasDerivAt (fun x => b*cos (x-s)) (b*(-sin (t-s))) t := by
    simpa using ((hasDerivAt_id' t).sub_const s).cos.const_mul b
  have h := ((((hasDerivAt_arccos hl.ne' hr.ne).comp t hg).const_mul (d:ℝ)).cos.const_mul a)
  have he : traceForm d (a • cheb d b s)=fun x => a*cos (d*arccos (b*cos (x-s))) :=
    funext (fun x => by rw [trace_scale,cheb_trace d hb.le])
  have hv := trace_derivative ((cheb_form d b s).scale a) t
  rw [he] at hv
  rw [hv.unique h,chebQuotient,trace_scale]
  simp only [Function.comp_apply]
  rw [←chebU_trace hd hb.le,←sin_arccos]
  field_simp [show sin (arccos (b*cos (t-s)))≠0 from hu.ne']

theorem cheb_factor (hd : 0<d) (hb : |b|<1) (a s : ℝ) :
    rotor d (a • cheb d b s)=chebQuotient d a b s*transverse s := by
  have hq : Form (d-1) (chebQuotient d a b s) := (chebU_form _ _ _).scale _
  have ht : Form 1 (transverse s) := axis_form _ _
  have hf := hq.mul ht
  rw [Nat.sub_add_cancel hd] at hf
  refine trace_ext ((cheb_form d b s).scale a).rotor hf (fun t _ => ?_)
  have hv := trace_mul hq ht t
  rw [Nat.sub_add_cancel hd,transverse_value] at hv
  rw [cheb_derivative hd hb,hv,mul_comm]

end
end StructureCompetition.BinaryForms
