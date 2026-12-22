module

public import StructureCompetition.CubicTransition.IntegralsConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# An exact identity near the critical drift boundary

For nonnegative drift the gauge has only its linear branch. Multiplying
by its reciprocal and integrating expresses the scaled level in terms
of the first moment of M against the optimal density.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set MeasureTheory Spacing

variable {t α c x : ℝ}

/-- The mean of the unweighted critical profile. -/
theorem criticalM_integral (ht : 1 ≤ t) :
    (∫ x in (0:ℝ)..1, criticalM t x) = 2*(t+1)/(2*t+1) := by
  have hr := (criticalR_bounds ht).1
  have ht' : 0 < t+1 := by linarith
  have hp : 0 < 2*t+1 := by linarith
  have h1 := Real.continuous_rpow_const hr.le
  have h2 : Continuous (fun x : ℝ => (1-x)^criticalR t) := h1.comp (show Continuous (fun x : ℝ => 1-x) by fun_prop)
  have hsym := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun u : ℝ => u ^ criticalR t) 1
  rw [sub_self,sub_zero] at hsym
  unfold criticalM
  rw [intervalIntegral.integral_add (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1), hsym,
    integral_rpow (.inl (show -1 < criticalR t by linarith)), Real.one_rpow,
    Real.zero_rpow (show criticalR t+1 ≠ 0 by linarith), sub_zero,
    show criticalR t + 1 = (2*t+1)/(t+1) by unfold criticalR; field_simp; ring]
  field_simp
  ring

noncomputable def criticalMoment (t α c : ℝ) :=
  ∫ x in (0:ℝ)..1, criticalM t x * (criticalG t α c x)⁻¹

lemma criticalG_nonneg_drift (ht : 1 ≤ t) (hα : 0 ≤ α) (hc : 0 < c)
    (hx : x ∈ Icc (0:ℝ) 1) :
    criticalG t α c x = (t+1) * (c ^ (1/(t+1)) * criticalM t x) + t*α := by
  have h := (neg_nonpos.mpr hα).trans (criticalA_pos ht hc hx).le
  rw [criticalG, gaugeBranch, ite_eq_left h]
  rfl

theorem critical_root_upper (ht : 1 ≤ t) (hα : 0 ≤ α)
    (hc : IsLevel 0 (criticalG t α) c) :
    c ^ (1/(t+1)) ≤ (1-t*α)/(t+1) := by
  have hp := Real.rpow_pos_of_pos hc.1 (1/(t+1))
  have h := (critical_total_bounds ht α hc.1).2
  rw [hc.2,one_le_inv₀ (gaugeBranch_pos ht α hp),gaugeBranch,
    ite_eq_left ((neg_nonpos.mpr hα).trans hp.le)] at h
  apply (le_div_iff₀' (by linarith : 0 < t+1)).mpr
  linarith

/-- Exact moment identity before taking the one-sided limit. -/
theorem critical_moment_identity (ht : 1 ≤ t) (hα : 0 ≤ α)
    (hc : IsLevel 0 (criticalG t α) c) :
    (t+1) * c ^ (1/(t+1)) * criticalMoment t α c = 1-t*α := by
  let g := criticalG t α c
  have hg := criticalG_positive ht α hc.1
  have hmass : (∫ x in (0:ℝ)..1, (g x)⁻¹) = 1 := hc.2
  rw [criticalMoment, ← intervalIntegral.integral_const_mul]
  calc
    _ = ∫ x in (0:ℝ)..1, 1 - t*α * (g x)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      have hp : 0 < g x := hg.pos x hx
      change (t+1) * c ^ (1/(t+1)) * (criticalM t x * (g x)⁻¹) = _
      have he : (t+1) * c ^ (1/(t+1)) * criticalM t x = g x - t*α := by
        unfold g
        rw [criticalG_nonneg_drift ht hα hc.1 hx]
        ring
      rw [← mul_assoc, he, sub_mul, mul_inv_cancel₀ hp.ne']
    _ = _ := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((hg.int unit_left unit_right).const_mul (t*α)),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hmass]
      simp

theorem critical_root_ratio (ht : 1 ≤ t) (hα : 0 ≤ α)
    (hc : IsLevel 0 (criticalG t α) c) :
    c ^ (1/(t+1)) / (1-t*α) = 1 / ((t+1) * criticalMoment t α c) := by
  have hp := Real.rpow_pos_of_pos hc.1 (1/(t+1))
  rw [← critical_moment_identity ht hα hc, mul_comm (t+1), mul_assoc]
  simpa only [mul_one] using (mul_div_mul_left (1:ℝ) ((t+1)*criticalMoment t α c) hp.ne')

end StructureCompetition.CubicTransition
