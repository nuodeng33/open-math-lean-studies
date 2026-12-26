module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open MeasureTheory Set

def band (a b : ℝ) : ℝ → ℝ := (Ioc a b).indicator (fun _ => 1)

variable {a b y x t : ℝ}

lemma band_zero (h : t ≤ a ∨ b < t) : band a b t = 0 :=
  indicator_of_notMem (show t ∉ Ioc a b by rw [mem_Ioc];rcases h with h|h <;> grind) _

lemma band_one (h : a < t) (h' : t ≤ b) : band a b t = 1 :=
  indicator_of_mem (show t ∈ Ioc a b from ⟨h,h'⟩) _

lemma band_bounds (a b t : ℝ) : 0 ≤ band a b t ∧ band a b t ≤ 1 := by
  by_cases h : t ∈ Ioc a b
  · rw [band_one h.1 h.2];norm_num
  rw [band,indicator_of_notMem h];norm_num

lemma band_integrable (a b : ℝ) : Integrable (band a b) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))

lemma band_length (a b : ℝ) : (∫ t, band a b t) = max (b-a) 0 := by
  rw [band,integral_indicator measurableSet_Ioc,setIntegral_const,Real.volume_real_Ioc,
    smul_eq_mul,mul_one]

lemma band_area (h : a ≤ b) : (∫ t, band a b t) = b-a := by
  rw [band_length,max_eq_left (sub_nonneg.mpr h)]

/-- Unit mass with a terminal segment of height one and a longer strip of height half. -/
def strip (y x t : ℝ) := (band (y+x-2) y t + band (y-x) y t)/2

lemma strip_bounds (y x t : ℝ) : 0 ≤ strip y x t ∧ strip y x t ≤ 1 := by
  unfold strip
  constructor <;> linarith [band_bounds (y+x-2) y t,band_bounds (y-x) y t]

lemma strip_integrable (y x : ℝ) : Integrable (strip y x) :=
  ((band_integrable _ _).add (band_integrable _ _)).div_const _

lemma strip_mass (y : ℝ) (h : x ∈ Icc (0:ℝ) 1) : (∫ t, strip y x t) = 1 := by
  unfold strip
  rw [integral_div,integral_add (band_integrable ..) (band_integrable ..),
    band_area (show y+x-2 ≤ y by linarith [h.2]),
    band_area (show y-x ≤ y by linarith [h.1])]
  ring

lemma strip_early (hx : x ≤ 1) (ht : t ≤ y+x-2) : strip y x t = 0 := by
  rw [strip,band_zero (Or.inl ht),band_zero (Or.inl (show t ≤ y-x by linarith))]
  norm_num

lemma strip_late (x : ℝ) (ht : y < t) : strip y x t = 0 := by
  rw [strip,band_zero (Or.inr ht),band_zero (Or.inr ht)]
  norm_num

lemma strip_half (ht : t ≤ y-x) : strip y x t ≤ 1/2 := by
  rw [strip,band_zero (Or.inl ht)]
  linarith [band_bounds (y+x-2) y t]

lemma strip_one (hx : x ≤ 1) (ht : y-x < t) (ht' : t ≤ y) : strip y x t = 1 := by
  rw [strip,band_one (by linarith : y+x-2 < t) ht',band_one ht ht']
  norm_num

end
end MultiplicationBudget.ReverseBounds
