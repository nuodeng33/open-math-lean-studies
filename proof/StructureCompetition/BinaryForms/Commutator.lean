module

public import StructureCompetition.BinaryForms.SignChoices

/-! Commuting an angular derivative past one constant directional derivative. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open scoped ContDiff
variable {d n : ℕ} {P Q : ℝ[X]} {f g : ℝ → ℝ} {s : ℝ}

theorem rotor_deriv (hp : Form d P) : traceForm d (rotor d P)=deriv (traceForm d P) :=
  funext fun t => (trace_derivative hp t).deriv.symm

theorem sweep_sum (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (d : ℕ) (q : ℝ) :
    sweep d q (f+g)=sweep d q f+sweep d q g := by
  funext t
  rw [Pi.add_apply,sweep_apply,sweep_apply,sweep_apply,Pi.add_apply,deriv_add (hf t) (hg t)]
  ring

theorem sweep_derivative (hf : ContDiff ℝ ∞ f) (d : ℕ) (q : ℝ) :
    sweep d q (deriv f)=sweep d (q+π/2) f+deriv (sweep d q f) := by
  obtain ⟨df,cf⟩ := contDiff_infty_iff_deriv.mp hf
  have dg := (contDiff_infty_iff_deriv.mp cf).1
  funext t
  have hc : HasDerivAt (fun z => cos (z-q)) (-sin (t-q)) t := by
    simpa using ((hasDerivAt_id' t).sub_const q).cos
  have hs : HasDerivAt (fun z => sin (z-q)) (cos (t-q)) t := by
    simpa using ((hasDerivAt_id' t).sub_const q).sin
  have hh := (((hs.const_mul (d:ℝ)).mul (df t).hasDerivAt).add
    (hc.mul (dg t).hasDerivAt)).deriv
  rw [Pi.add_apply,sweep_apply,sweep_apply,show t-(q+π/2)=t-q-π/2 by ring,
    sin_sub_pi_div_two,cos_sub_pi_div_two]
  rw [sweep,hh]
  ring

theorem add_mixtures (d : ℕ) (S : Finset ℝ) (a b : ℝ → ℝ) :
    mixture d S a+mixture d S b=mixture d S (fun t => a t+b t) := by
  simp only [mixture,add_smul,Finset.sum_add_distrib]

def blend (d : ℕ) (S : Finset ℝ) (a b : ℝ → ℝ) :=
  mixture d S a + rotor d (mixture d S b)

theorem blend_form (d : ℕ) (S : Finset ℝ) (a b : ℝ → ℝ) : Form d (blend d S a b) :=
  (mixture_form _ _ _).add (mixture_form _ _ _).rotor

theorem sweep_blend (d : ℕ) (q : ℝ) (S : Finset ℝ) (a b : ℝ → ℝ) :
    sweep (d+1) q (traceForm (d+1) (blend (d+1) S a b)) =
      traceForm d (blend d S
        (fun t => incline (d+1) q a t+incline (d+1) (q+π/2) b t) (incline (d+1) q b)) := by
  have he (n : ℕ) (u v : ℝ → ℝ) :
      traceForm n (blend n S u v)=traceForm n (mixture n S u)+
        deriv (traceForm n (mixture n S v)) := by
    rw [←rotor_deriv (mixture_form _ _ _)]
    exact funext (trace_add _ _ _)
  have hf (u) := trace_smooth (d+1) (mixture (d+1) S u) ∞
  rw [he,he,sweep_sum (contDiff_infty_iff_deriv.mp (hf a)).1
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (hf b)).2).1,
    sweep_derivative (hf b),sweep_mixture,sweep_mixture,sweep_mixture,
    ←add_mixtures,←add_assoc]
  exact congrArg (fun f => f+deriv (traceForm d (mixture d S (incline (d+1) q b))))
    (funext (trace_add _ _ _)).symm

end
end StructureCompetition.BinaryForms
