module

public import StructureCompetition.BinaryForms.Interpolate
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Taylor comparison along an arbitrary signed angular velocity. The time parameter is positive. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

theorem shifted_trace_deriv (h : Form d P) (x a s : ℝ) :
    HasDerivAt (fun t => traceForm d P (x+t*a))
      (traceForm d (rotor d P) (x+s*a)*a) s := by
  have g : HasDerivAt (fun t => x+t*a) a s := by
    simpa using (((hasDerivAt_id' s).mul_const a).const_add x)
  exact (trace_derivative h _).comp s g

theorem trace_taylor (h : Form d P) (x a : ℝ) {t : ℝ} (ht : 0<t) :
    ∃ u ∈ Ioo (0:ℝ) t, traceForm d P (x+t*a)=
      traceForm d P x + t*(a*traceForm d (rotor d P) x) +
      t^2*(a^2*traceForm d (rotor d (rotor d P)) (x+u*a)/2) := by
  let f s := traceForm d P (x+s*a) - s*(traceForm d (rotor d P) x*a)
  let f' s := traceForm d (rotor d P) (x+s*a)*a - traceForm d (rotor d P) x*a
  have hf (s : ℝ) : HasDerivAt f (f' s) s := by
    simpa only [one_mul] using! (shifted_trace_deriv h x a s).sub
      ((hasDerivAt_id' s).mul_const (traceForm d (rotor d P) x*a))
  have hh (s : ℝ) : HasDerivAt (fun s : ℝ => s^2) (2*s) s := by
    simpa using! (hasDerivAt_id' s).pow 2
  obtain ⟨v,hv,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' ht
    (fun s _ => (hf s).continuousAt.continuousWithinAt) (fun s _ => hf s)
    (fun s => s^2) (fun s => 2*s) (by fun_prop) (fun s _ => hh s)
  obtain ⟨u,hu,he'⟩ := exists_hasDerivAt_eq_slope
    (fun s => traceForm d (rotor d P) (x+s*a))
    (fun s => traceForm d (rotor d (rotor d P)) (x+s*a)*a) hv.1
    (fun s _ => (shifted_trace_deriv h.rotor x a s).continuousAt.continuousWithinAt)
    (fun s _ => shifted_trace_deriv h.rotor x a s)
  rw [sub_zero,zero_mul,add_zero,eq_div_iff hv.1.ne'] at he'
  simp only [f,f',zero_mul,add_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero] at he
  refine ⟨u,⟨hu.1,hu.2.trans hv.2⟩,?_⟩
  apply mul_left_cancel₀ hv.1.ne'
  linarith only [he,congrArg (fun z : ℝ => t^2*a*z) he']

end
end StructureCompetition.BinaryForms
