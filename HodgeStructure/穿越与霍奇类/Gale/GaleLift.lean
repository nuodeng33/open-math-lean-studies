import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace GaleCharge

abbrev C := AddCircle (1 : ℝ)

instance probCircle : IsProbabilityMeasure (volume : Measure C) where
  measure_univ := by simp [C, AddCircle.measure_univ]

abbrev μ : Measure (C × C) := (volume : Measure C).prod volume

def center (x : C) : ℝ := (AddCircle.equivIoc 1 (-1/2) x).val

theorem center_meas : Measurable center :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIoc 1 (-1/2)).measurable

@[simp] theorem coe_center (x : C) : (center x : C) = x := AddCircle.coe_equivIoc

theorem center_bounds (x : C) : -(1/2 : ℝ) < center x ∧ center x ≤ 1/2 := by
  have h : center x ∈ Ioc (-1/2 : ℝ) (-1/2 + 1) := (AddCircle.equivIoc 1 (-1/2) x).property
  constructor <;> linarith [h.1,h.2]

theorem center_integral : ∫ x : C, center x = 0 := by
  change (∫ x : C, AddCircle.liftIoc 1 (-1/2) (fun y : ℝ => y) x) = 0
  rw [AddCircle.integral_liftIoc_eq_intervalIntegral, integral_id]
  norm_num

theorem center_second : ∫ x : C, (center x)^2 = 1/12 := by
  change (∫ x : C, AddCircle.liftIoc 1 (-1/2) (fun y : ℝ => y^2) x) = 1/12
  rw [AddCircle.integral_liftIoc_eq_intervalIntegral, integral_pow]
  norm_num

theorem center_min {y : ℝ} {x : C} (hy : (y : C) = x) :
    (center x)^2 ≤ y^2 ∧ ((center x)^2 = y^2 → y = center x ∨ center x = 1/2) := by
  have hh : ((y - center x : ℝ) : C) = 0 := by
    rw [AddCircle.coe_sub, hy, coe_center, sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff 1).mp hh
  rw [zsmul_eq_mul, mul_one] at hk
  obtain ⟨ha,hb⟩ := center_bounds x
  rcases lt_trichotomy k 0 with hl|he|hr
  · have km : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have h₁ : y < center x := by linarith
    have h₂ : y ≤ -center x := by linarith
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr h₁.le) (sub_nonneg.mpr h₂)]
    · intro eq
      right
      by_contra he
      have h₃ : y < -center x := by linarith [lt_of_le_of_ne hb he]
      nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₃)]
  · have h : y = center x := by simp [he] at hk; linarith
    simp [h]
  · have kp : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have h₃ : -center x < y := by linarith
    have h₄ : center x < y := by linarith
    have hne : (center x)^2 < y^2 := by
      nlinarith [mul_pos (sub_pos.mpr h₃) (sub_pos.mpr h₄)]
    exact ⟨hne.le, fun eq => False.elim (hne.ne eq)⟩

end GaleCharge
