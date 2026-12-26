import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

open Set MeasureTheory
open scoped ENNReal
namespace ChapterSixVolume
noncomputable section

/-- Uniform probability on the original real coefficient interval. -/
def unitLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • (volume.restrict (Icc (-1) 1))

theorem unitLaw_univ : unitLaw univ = 1 := by
  rw [unitLaw, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc]
  norm_num [smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

/-- Exactly the section of a shifted radius test inside the original unit cube. -/
def test (d r : ℝ) : Set ℝ := {x | |x + d| ≤ r}

theorem test_eq (d r : ℝ) : test d r = Icc (-r-d) (r-d) := by
  ext x
  simp only [test, mem_ofPred_eq, mem_Icc, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem measurableSet_test (d r : ℝ) : MeasurableSet (test d r) := by
  rw [test_eq]
  exact measurableSet_Icc

theorem unitLaw_test (d r : ℝ) :
    unitLaw (test d r) = ENNReal.ofReal ((min 1 (r-d) - max (-1) (-r-d)) / 2) := by
  rw [unitLaw, smul_apply, Measure.restrict_apply (measurableSet_test _ _), test_eq]
  have he : Icc (-r-d) (r-d) ∩ Icc (-1 : ℝ) 1 =
      Icc (max (-1) (-r-d)) (min 1 (r-d)) := by
    ext x
    simp only [mem_inter_iff, mem_Icc, max_le_iff, le_min_iff]
    tauto
  rw [he, Real.volume_Icc, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
  simp only [smul_eq_mul]
  rw [mul_comm]
  norm_num [div_eq_mul_inv]

/-- Paper's continuous section probability, with no independence assumption. -/
def sectionLower (r s : ℝ) : ℝ := max 0 (min 1 (min r ((1 + r - s) / 2)))

theorem sectionLower_nonneg (r s : ℝ) : 0 ≤ sectionLower r s := le_max_left _ _

theorem sectionLower_le_one (r s : ℝ) : sectionLower r s ≤ 1 := by
  unfold sectionLower
  exact max_le (by norm_num) (min_le_left _ _)

theorem unitLaw_test_lower {r s d : ℝ} (_hr : 0 ≤ r) (hd : |d| ≤ s) :
    ENNReal.ofReal (sectionLower r s) ≤ unitLaw (test d r) := by
  rw [unitLaw_test]
  have hd' := abs_le.mp hd
  have hb : min 1 (min r ((1 + r - s) / 2)) ≤
      (min 1 (r-d) - max (-1) (-r-d)) / 2 := by
    rcases le_total 1 (r-d) with h1 | h1 <;>
      rcases le_total (-1 : ℝ) (-r-d) with h2 | h2
    · rw [min_eq_left h1, max_eq_right h2]
      have hh := (min_le_right (1:ℝ) _).trans (min_le_right r ((1+r-s)/2))
      linarith [hd'.1]
    · rw [min_eq_left h1, max_eq_left h2]
      have hh := min_le_left (1:ℝ) (min r ((1+r-s)/2))
      linarith
    · rw [min_eq_right h1, max_eq_right h2]
      have hh := (min_le_right (1:ℝ) _).trans (min_le_left r ((1+r-s)/2))
      linarith
    · rw [min_eq_right h1, max_eq_left h2]
      have hh := (min_le_right (1:ℝ) _).trans (min_le_right r ((1+r-s)/2))
      linarith [hd'.2]
  unfold sectionLower
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]
  exact ENNReal.ofReal_le_ofReal hb

theorem unitLaw_test_upper {d r : ℝ} (_hr : 0 ≤ r) :
    unitLaw (test d r) ≤ ENNReal.ofReal r := by
  rw [unitLaw_test]
  apply ENNReal.ofReal_le_ofReal
  linarith [min_le_right (1:ℝ) (r-d), le_max_right (-1:ℝ) (-r-d)]

/-- For the maximizing coordinate, at least one of the two signs succeeds. -/
theorem one_sign_succeeds {r s d : ℝ} (hr : 1 ≤ r) (hs : s ≤ 1+r) (hd : |d| ≤ s) :
    (1:ℝ) ∈ test d r ∨ (-1:ℝ) ∈ test d r := by
  unfold test
  change |1+d| ≤ r ∨ |-1+d| ≤ r
  have hd' := abs_le.mp hd
  rcases le_total 0 d with h | h
  · right
    rw [abs_le]
    constructor <;> linarith
  · left
    rw [abs_le]
    constructor <;> linarith

theorem both_signs_succeed {r s d : ℝ} (hr : 1+s ≤ r) (hd : |d| ≤ s) :
    (1:ℝ) ∈ test d r ∧ (-1:ℝ) ∈ test d r := by
  unfold test
  change |1+d| ≤ r ∧ |-1+d| ≤ r
  have hd' := abs_le.mp hd
  constructor <;> rw [abs_le] <;> constructor <;> linarith [hd'.1,hd'.2]

/-- Actual Fubini step for the ordering of the tests.
No independence of the successive success events is needed. -/
theorem conditional_lower {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (A : Set α) (B : Set (α × β))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (p : ℝ≥0∞)
    (hsec : ∀ x ∈ A, p ≤ ν ((Prod.mk x) ⁻¹' B)) :
    p * μ A ≤ (μ.prod ν) B := by
  rw [Measure.prod_apply hB]
  calc
    p * μ A = ∫⁻ x, A.indicator (fun _ => p) x ∂μ := by
      rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    _ ≤ _ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ A
      · simpa only [indicator_of_mem hx] using hsec x hx
      · simp [hx]

/-- The dual Fubini step for a bad-event upper bound. -/
theorem conditional_upper {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (A : Set α) (B : Set (α × β))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (p : ℝ≥0∞)
    (hsec : ∀ x ∈ A, ν ((Prod.mk x) ⁻¹' B) ≤ p)
    (hnone : ∀ x ∉ A, (Prod.mk x) ⁻¹' B = ∅) :
    (μ.prod ν) B ≤ p * μ A := by
  rw [Measure.prod_apply hB]
  calc
    _ ≤ ∫⁻ x, A.indicator (fun _ => p) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ A
      · simpa only [indicator_of_mem hx] using hsec x hx
      · simp [hx, hnone x hx]
    _ = _ := by
      rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]

/-- The two high-odd exceptional coefficients are a triangular section:
the shift in the second test can depend on the first coordinate. -/
def triangularTest (d : ℝ) (e : ℝ → ℝ) (r s : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ test d r ∧ x.2 ∈ test (e x.1) s}

theorem triangularTest_measurable {d r s : ℝ} {e : ℝ → ℝ} (he : Measurable e) :
    MeasurableSet (triangularTest d e r s) := by
  change MeasurableSet ({x : ℝ × ℝ | |x.1+d|≤r} ∩ {x | |x.2+e x.1|≤s})
  apply MeasurableSet.inter
  · exact measurableSet_le (continuous_abs.measurable.comp (measurable_fst.add measurable_const)) measurable_const
  · exact measurableSet_le (continuous_abs.measurable.comp (measurable_snd.add (he.comp measurable_fst))) measurable_const

theorem triangle_volume_upper {d r s : ℝ} {e : ℝ → ℝ} (he : Measurable e)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (unitLaw.prod unitLaw) (triangularTest d e r s) ≤ ENNReal.ofReal (r*s) := by
  let _ : IsFiniteMeasure unitLaw := ⟨by rw [unitLaw_univ]; simp⟩
  have hz := conditional_upper unitLaw unitLaw (test d r) (triangularTest d e r s)
    (measurableSet_test d r) (triangularTest_measurable he) (ENNReal.ofReal s)
    (fun x hx => by
      have hset : (Prod.mk x ⁻¹' triangularTest d e r s) = test (e x) s := by
        ext y
        simp [triangularTest,hx]
      rw [hset]
      exact unitLaw_test_upper hs)
    (fun x hx => by ext y; simp [triangularTest,hx])
  calc
    _ ≤ ENNReal.ofReal s * unitLaw (test d r) := hz
    _ ≤ ENNReal.ofReal s * ENNReal.ofReal r := by gcongr; exact unitLaw_test_upper hr
    _ = ENNReal.ofReal (r*s) := by rw [← ENNReal.ofReal_mul hs, mul_comm s r]

#print axioms unitLaw_test_lower
#print axioms conditional_lower
#print axioms triangle_volume_upper
end
end ChapterSixVolume
