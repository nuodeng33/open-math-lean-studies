module

public import StructureCompetition.BinaryForms.DiskPolynomial

/-! Differentiate on the unit circle to identify the critical polynomial without a choice of phase. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {A : ℕ → ℂ}

def diskCritical (d : ℕ) (H : ℂ[X]) := X*derivative H-C (d:ℂ)*H

theorem diskCritical_eval (d : ℕ) (H : ℂ[X]) (z : ℂ) :
    (diskCritical d H).eval z=z*(derivative H).eval z-d*H.eval z := by
  simp only [diskCritical,eval_sub,eval_mul,eval_X,eval_C]

theorem diskCritical_degree (hd : 0<d) (A : ℕ → ℂ) :
    (diskCritical d (diskPolynomial d A)).natDegree≤2*d := by
  have hh := disk_degree d A
  refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans hh))
  apply natDegree_mul_le.trans
  rw [natDegree_X]
  have hv := natDegree_derivative_le (diskPolynomial d A)
  omega

theorem deriv_cis (t : ℝ) : HasDerivAt cis (cis t*Complex.I) t := by
  have hh := (((hasDerivAt_id' t).ofReal_comp).mul_const Complex.I).cexp
  rwa [Complex.ofReal_one,one_mul] at hh

theorem deriv_mode_cis (d : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => cis (d*x)) ((d:ℂ)*(cis (d*t)*Complex.I)) t := by
  have hh := (deriv_cis (d*t)).scomp t ((hasDerivAt_id' t).const_mul (d:ℝ))
  rwa [mul_one,Complex.real_smul,Complex.ofReal_natCast] at hh

theorem FourierData.disk_critical_angle (h : FourierData d P A) (t : ℝ) :
    Complex.I*(diskCritical d (diskPolynomial d A)).eval (cis t)=
      2*cis (d*t)*(traceForm d (rotor d P) t:ℂ) := by
  have hl := ((diskPolynomial d A).hasDerivAt (cis t)).comp t (deriv_cis t)
  have hr := ((deriv_mode_cis d t).const_mul 2).mul (trace_derivative h.form t).ofReal_comp
  have he := hl.unique (hr.congr_of_eventuallyEq (Eventually.of_forall h.disk_angle))
  rw [diskCritical_eval,h.disk_angle]
  linear_combination he

theorem FourierData.disk_critical_zero (h : FourierData d P A) (t : ℝ) :
    (diskCritical d (diskPolynomial d A)).eval (cis t)=0 ↔
      traceForm d (rotor d P) t=0 := by
  have he := h.disk_critical_angle t
  rw [←mul_eq_zero_iff_left Complex.I_ne_zero,he,
    mul_eq_zero_iff_left (mul_ne_zero (by norm_num) (cis_ne _)),Complex.ofReal_eq_zero]

end
end StructureCompetition.BinaryForms
