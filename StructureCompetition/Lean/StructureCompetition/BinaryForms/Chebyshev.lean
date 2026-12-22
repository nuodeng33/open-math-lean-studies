module

public import StructureCompetition.BinaryForms.ArcLift

/-! Homogeneous Chebyshev polynomials with a scaled argument in a freely chosen direction. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {b : ℝ}

def cheb : ℕ → ℝ → ℝ → ℝ[X]
  | 0, _, _ => 1
  | 1, b, s => b • axis 1 s
  | d+2, b, s => (2*b) • (cheb (d+1) b s * axis 1 s) - cheb d b s * radial 1

theorem cheb_form (d : ℕ) (b s : ℝ) : Form d (cheb d b s) := by
  induction d using Nat.twoStepInduction with
  | zero => simp [cheb,Form]
  | one => exact (axis_form 1 s).scale b
  | more d ih hg =>
    rw [cheb]
    exact ((hg.mul (axis_form _ _)).scale _).sub (ih.mul (radial_form 1))

theorem cheb_cos (d : ℕ) (b s t u : ℝ) (he : b*cos (t-s)=cos u) :
    traceForm d (cheb d b s) t=cos (d*u) := by
  induction d using Nat.twoStepInduction with
  | zero => simp [traceForm,hom,cheb]
  | one => simp [cheb,trace_scale,axis_value,he]
  | more d ih hg =>
    have hm := trace_mul (cheb_form d b s) (radial_form 1) t
    rw [radial_trace,mul_one,ih,mul_one] at hm
    rw [cheb,trace_sub,trace_scale,trace_mul (cheb_form (d+1) b s) (axis_form 1 s),hg,
      axis_value,pow_one,hm]
    have hh := two_mul_cos_mul_cos ((d+1:ℕ)*u) u
    rw [←he,show ((d+1:ℕ):ℝ)*u-u=d*u by push_cast;ring,
      show ((d+1:ℕ):ℝ)*u+u=((d+2:ℕ):ℝ)*u by push_cast;ring] at hh
    linarith only [hh]

theorem cheb_trace (d : ℕ) (hb : |b|≤1) (s t : ℝ) :
    traceForm d (cheb d b s) t=cos (d*arccos (b*cos (t-s))) := by
  have hv : |b*cos (t-s)|≤1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (abs_cos_le_one _)
  exact cheb_cos _ _ _ _ _ (cos_arccos (abs_le.mp hv).1 (abs_le.mp hv).2).symm

theorem cheb_feasible (d : ℕ) (hb : |b|≤1) (s : ℝ) : Feasible d (cheb d b s) := by
  refine (spectral_le_iff _ _ _).mpr (fun t => ?_)
  rw [cheb_trace _ hb]
  exact abs_cos_le_one _

theorem cheb_stationary (d : ℕ) (hb : |b|≤1) (s : ℝ) :
    traceForm d (rotor d (cheb d b s)) s=0 := by
  let g (t : ℝ) := 2*s-t
  have he : traceForm d (cheb d b s) ∘ g=traceForm d (cheb d b s) := by
    funext t
    rw [Function.comp_apply,cheb_trace _ hb,cheb_trace _ hb,
      show g t-s= -(t-s) by unfold g;ring,cos_neg]
  have hs : g s=s := by unfold g;ring
  have hg : HasDerivAt g (-1) s := (hasDerivAt_id' s).const_sub _
  have hh := (trace_derivative (cheb_form d b s) (g s)).comp _ hg
  rw [he,hs] at hh
  linarith only [hh.unique (trace_derivative (cheb_form d b s) s)]

end
end StructureCompetition.BinaryForms
