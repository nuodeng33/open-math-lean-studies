module

public import StructureCompetition.BinaryForms.Rotor
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The derivative formula extends through the vertical line and detects every contact, including flat extrema. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

open Real

theorem trace_smooth (d : ℕ) (P : ℝ[X]) (k : WithTop ℕ∞) : ContDiff ℝ k (traceForm d P) := by
  unfold traceForm hom
  fun_prop

theorem rotor_eval (d : ℕ) (P : ℝ[X]) (x : ℝ) :
    (rotor d P).eval x=(1+x^2)*(derivative P).eval x - d*x*P.eval x := by
  rw [rotor,edge,smul_eq_C_mul,eval_add,eval_mul,eval_sub,eval_mul,eval_mul,eval_C,eval_X]
  ring

theorem affine_derivative (h : Form d P) {t : ℝ} (hc : cos t≠0) :
    HasDerivAt (traceForm d P) (traceForm d (rotor d P) t) t := by
  have hp := (P.hasDerivAt (tan t)).comp t (hasDerivAt_tan hc)
  have hh := ((hasDerivAt_cos t).pow d).mul hp
  have eq : traceForm d P =ᶠ[𝓝 t] (cos^d * ((fun x => P.eval x) ∘ tan)) := by
    filter_upwards [continuous_cos.continuousAt.eventually_ne hc] with s hs
    exact trace_affine h hs
  have e := hh.congr_of_eventuallyEq eq
  have htan : 1+tan t^2=1/cos t^2 := by
    rw [tan_eq_sin_div_cos]
    field_simp
    linarith only [cos_sq_add_sin_sq t]
  convert e using 1
  rw [trace_affine h.rotor hc,rotor_eval,htan,tan_eq_sin_div_cos]
  simp only [Function.comp_apply,Pi.pow_apply,tan_eq_sin_div_cos]
  cases d with
  | zero => simp [mul_comm]
  | succ d =>
    rw [Nat.succ_sub_one,pow_succ]
    field_simp
    ring

theorem cos_nonzero_dense : Dense {t : ℝ | cos t≠0} := by
  intro t
  rw [mem_closure_iff_frequently]
  by_contra h
  have e : cos =ᶠ[𝓝 t] (fun _ => 0) := by
    change ∀ᶠ s in 𝓝 t, cos s=0
    simpa only [not_frequently,Set.mem_ofPred_eq,not_ne_iff] using h
  have c : cos t=0 := e.self_of_nhds
  have s := e.deriv_eq
  rw [(hasDerivAt_cos t).deriv,deriv_const'] at s
  have v := cos_sq_add_sin_sq t
  rw [c,show sin t=0 by linarith only [s]] at v
  norm_num at v

theorem trace_derivative (h : Form d P) (t : ℝ) :
    HasDerivAt (traceForm d P) (traceForm d (rotor d P) t) t := by
  have hc := trace_smooth d P 1
  have e : deriv (traceForm d P)=traceForm d (rotor d P) :=
    Continuous.ext_on cos_nonzero_dense (hc.continuous_deriv le_rfl) (trace_continuous _ _)
      (fun _ hne => (affine_derivative h hne).deriv)
  rw [←e]
  exact (hc.differentiable one_ne_zero t).hasDerivAt

theorem contact_stationary (h : Form d P) (hf : Feasible d P) {t : ℝ} (ha : Active d P t) :
    traceForm d (rotor d P) t=0 := by
  have hb (s : ℝ) := abs_le.mp ((trace_le d P s).trans hf)
  rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp ha with he|he
  · have hm : IsLocalMax (traceForm d P) t :=
      Eventually.of_forall fun s => (hb s).2.trans_eq he.symm
    exact hm.hasDerivAt_eq_zero (trace_derivative h _)
  have hm : IsLocalMin (traceForm d P) t :=
    Eventually.of_forall fun s => he.trans_le (hb s).1
  exact hm.hasDerivAt_eq_zero (trace_derivative h _)

def Nonconstant (d : ℕ) (P : ℝ[X]) := ∃ s t, traceForm d P s≠traceForm d P t

theorem rotor_ne_zero (h : Form d P) (hn : Nonconstant d P) : rotor d P≠0 := by
  intro e
  obtain ⟨s,t,hst⟩ := hn
  apply hst
  apply is_const_of_deriv_eq_zero (fun y => (trace_derivative h y).differentiableAt)
  intro x
  rw [(trace_derivative h x).deriv,e]
  simp [traceForm,hom]

end
end StructureCompetition.BinaryForms
