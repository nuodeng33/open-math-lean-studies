module

public import StructureCompetition.BinaryForms.LowExclusion
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A two-term positive sum has a supporting line in logarithmic coordinates. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {u v s t b : ℝ}

theorem logarithmic_tangent (hu : 0≤u) (hv : 0≤v) (hs : 0<s) (ht : 0<t)
    (ha : 0<u+v*s^2) :
    (v*s^2/(u+v*s^2))*(2*(log t-log s))≤log (u+v*t^2)-log (u+v*s^2) := by
  let a := u+v*s^2
  have ha' : 0<a := ha
  have he := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ)∈Ioi 0 from zero_lt_one)
    (show (t/s)^2∈Ioi (0:ℝ) from by exact pow_pos (div_pos ht hs) 2)
    (show 0≤u/a by positivity) (show 0≤v*s^2/a by positivity)
    (by rw [←add_div,show u+v*s^2=a from rfl,div_self ha'.ne'])
  have hi : 0<u+v*t^2 := by
    rcases hu.eq_or_lt with h|h
    · rw [←h,zero_add] at ha ⊢
      exact mul_pos (pos_of_mul_pos_left ha (sq_nonneg _)) (sq_pos_of_pos ht)
    positivity
  simp only [smul_eq_mul,Real.log_one,mul_zero,zero_add,mul_one] at he
  rw [show u/a+v*s^2/a*(t/s)^2=(u+v*t^2)/a by field_simp,
    Real.log_div hi.ne' ha'.ne',Real.log_pow,Real.log_div ht.ne' hs.ne'] at he
  push_cast at he
  exact he

def logChord (b : ℝ) (f : ℝ → ℝ) : Prop :=
  (-log b+log 4)*f b≤(-log b)*f (b/4)+log 4*f 1

theorem logChord.const (b c : ℝ) : logChord b (fun _ => c) := by
  unfold logChord
  exact le_of_eq (by ring)

theorem logChord.add {f g : ℝ → ℝ} (h : logChord b f) (k : logChord b g) :
    logChord b (fun t => f t+g t) := by
  unfold logChord at *
  linarith only [h,k]

theorem quadratic_chord (hu : 0≤u) (hv : 0≤v) (hb : b∈Ioo (0:ℝ) 1)
    (ha : 0<u+v*b^2) :
    logChord b (fun t => log (u+v*t^2)) := by
  obtain ⟨hp,hl⟩ := hb
  have hh := logarithmic_tangent hu hv hp (by positivity : (0:ℝ)<b/4) ha
  have hk := logarithmic_tangent hu hv hp zero_lt_one ha
  rw [Real.log_div hp.ne' (by norm_num)] at hh
  rw [Real.log_one] at hk
  unfold logChord
  linarith only [mul_le_mul_of_nonneg_left hh (neg_nonneg.mpr (Real.log_nonpos hp.le hl.le)),
    mul_le_mul_of_nonneg_left hk (Real.log_nonneg (by norm_num : (1:ℝ)≤4))]

end
end StructureCompetition.BinaryForms
