module

public import StructureCompetition.BinaryForms.CodimensionOne
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! The corresponding second-kind forms on the circle and the factor relating them to the angular derivative. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {b : ℝ}

def chebU : ℕ → ℝ → ℝ → ℝ[X]
  | 0, _, _ => 1
  | 1, b, s => (2*b) • axis 1 s
  | d+2, b, s => (2*b) • (chebU (d+1) b s * axis 1 s) - chebU d b s * radial 1

theorem chebU_form (d : ℕ) (b s : ℝ) : Form d (chebU d b s) := by
  induction d using Nat.twoStepInduction with
  | zero => simp [chebU,Form]
  | one => exact (axis_form 1 s).scale _
  | more d ih hg =>
    rw [chebU]
    exact ((hg.mul (axis_form _ _)).scale _).sub (ih.mul (radial_form 1))

theorem chebU_sin (d : ℕ) (b s t u : ℝ) (he : b*cos (t-s)=cos u) :
    traceForm d (chebU d b s) t*sin u=sin ((d+1:ℕ)*u) := by
  induction d using Nat.twoStepInduction with
  | zero => simp [traceForm,hom,chebU]
  | one =>
    rw [chebU,trace_scale,axis_value,pow_one,mul_assoc 2,he]
    norm_num
    rw [sin_two_mul]
    ring
  | more d ih hg =>
    have hm := trace_mul (chebU_form d b s) (radial_form 1) t
    rw [radial_trace,mul_one,mul_one] at hm
    rw [chebU,trace_sub,trace_scale,trace_mul (chebU_form (d+1) b s) (axis_form 1 s),
      axis_value,pow_one,hm,sub_mul,ih]
    have hh := two_mul_sin_mul_cos ((d+1+1:ℕ)*u) u
    rw [←he,show ((d+1+1:ℕ):ℝ)*u-u=((d+1:ℕ):ℝ)*u by push_cast;ring,
      show ((d+1+1:ℕ):ℝ)*u+u=((d+2+1:ℕ):ℝ)*u by push_cast;ring] at hh
    rw [←hg] at hh
    linarith only [hh]

theorem inside_argument (hb : |b|<1) (s t : ℝ) :
    -1<b*cos (t-s) ∧ b*cos (t-s)<1 := by
  apply abs_lt.mp
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans_lt hb

theorem chebU_trace (hd : 0<d) (hb : |b|≤1) (s t : ℝ) :
    traceForm (d-1) (chebU (d-1) b s) t*sin (arccos (b*cos (t-s)))=
      sin (d*arccos (b*cos (t-s))) := by
  have hv : |b*cos (t-s)|≤1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (abs_cos_le_one _)
  have h := chebU_sin (d-1) b s t _ (cos_arccos (abs_le.mp hv).1 (abs_le.mp hv).2).symm
  rwa [Nat.sub_add_cancel hd] at h

end
end StructureCompetition.BinaryForms
