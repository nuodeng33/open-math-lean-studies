import VolumeSections
import Mathlib.MeasureTheory.Constructions.Pi

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section

instance : IsProbabilityMeasure unitLaw := ⟨unitLaw_univ⟩

theorem unitLaw_centered (r : ℝ) (_hr : 0 ≤ r) :
    unitLaw (test 0 r) = ENNReal.ofReal (min 1 r) := by
  rw [unitLaw_test]
  simp only [sub_zero]
  congr 1
  have h : max (-1:ℝ) (-r) = -(min 1 r) := by
    rcases le_total 1 r with h | h
    · rw [min_eq_left h,max_eq_left (by linarith)]
    · rw [min_eq_right h,max_eq_right (by linarith)]
  rw [h]
  ring

def cubeLaw (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun (_ : ι) => unitLaw)

instance cubeLaw_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (cubeLaw ι) := by
  unfold cubeLaw
  infer_instance

def rowEvent {ι : Type*} (R : ι → ℝ) : Set (ι → ℝ) :=
  {u | ∀ i, |u i| ≤ R i}

theorem cubeLaw_rows {ι : Type*} [Fintype ι] (R : ι → ℝ) (hn : ∀ i, 0 ≤ R i) :
    cubeLaw ι (rowEvent R) = ∏ i, ENNReal.ofReal (min 1 (R i)) := by
  classical
  have he : rowEvent R = univ.pi (fun i => test 0 (R i)) := by
    ext u
    simp [rowEvent,test]
  rw [cubeLaw, he, Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact unitLaw_centered _ (hn i)

theorem rowEvent_measurable {ι : Type*} [Fintype ι] (R : ι → ℝ) :
    MeasurableSet (rowEvent R) := by
  have he : rowEvent R = univ.pi (fun i => test 0 (R i)) := by
    ext u
    simp [rowEvent,test]
  rw [he]
  exact MeasurableSet.univ_pi (fun i => measurableSet_test _ _)

/-- Exactly 13 even and 11 odd nonexceptional active coordinates. -/
abbrev SixData := (Fin 13 → ℝ) × (Fin 11 → ℝ)

def sixDataLaw : Measure SixData := (cubeLaw (Fin 13)).prod (cubeLaw (Fin 11))

def sixRadiusEvent (t x : ℝ) : Set SixData :=
  rowEvent (fun (i:Fin 13) => x ^ (i.val+1)) ×ˢ
  rowEvent (fun (i:Fin 11) => t * x ^ (i.val+3))

theorem sixRadiusEvent_measurable (t x : ℝ) : MeasurableSet (sixRadiusEvent t x) :=
  (rowEvent_measurable _).prod (rowEvent_measurable _)

theorem sixRadiusCDF {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    sixDataLaw (sixRadiusEvent t x) =
      (∏ i : Fin 13, ENNReal.ofReal (min 1 (x ^ (i.val+1)))) *
      (∏ i : Fin 11, ENNReal.ofReal (min 1 (t*x^(i.val+3)))) := by
  rw [sixDataLaw,sixRadiusEvent,Measure.prod_prod]
  rw [cubeLaw_rows _ (fun i => pow_nonneg hx _),
      cubeLaw_rows _ (fun i => mul_nonneg ht (pow_nonneg hx _))]

theorem power_rows_sum_even : ∑ i : Fin 13, (i.val+1) = 91 := by decide +kernel
theorem power_rows_sum_odd : ∑ i : Fin 11, (i.val+3) = 88 := by decide +kernel

theorem sixRadiusCDF_small {t x : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    sixDataLaw (sixRadiusEvent t x) = ENNReal.ofReal (t^11*x^179) := by
  rw [sixRadiusCDF ht hx]
  have h1 (i : Fin 13) : min 1 (x^(i.val+1)) = x^(i.val+1) :=
    min_eq_right (pow_le_one₀ hx hx1)
  have h2 (i : Fin 11) : min 1 (t*x^(i.val+3)) = t*x^(i.val+3) :=
    min_eq_right (calc
      t*x^(i.val+3) ≤ 1*x^(i.val+3) := mul_le_mul_of_nonneg_right ht1 (pow_nonneg hx _)
      _ ≤ 1 := by simpa using (pow_le_one₀ hx hx1 : x^(i.val+3) ≤ 1))
  simp only [h1,h2]
  simp only [ENNReal.ofReal_pow hx, ENNReal.ofReal_mul ht, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
    power_rows_sum_even,power_rows_sum_odd]
  rw [ENNReal.ofReal_mul (pow_nonneg ht _),ENNReal.ofReal_pow ht,ENNReal.ofReal_pow hx]
  rw [mul_left_comm (ENNReal.ofReal x ^ 91), ← pow_add]

theorem sixRadiusCDF_large {t x : ℝ} (ht : 0 ≤ t) (hx : 1 ≤ x) :
    sixDataLaw (sixRadiusEvent t x) =
      ∏ i : Fin 11, ENNReal.ofReal (min 1 (t*x^(i.val+3))) := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  rw [sixRadiusCDF ht hx0]
  have he (i : Fin 13) : min 1 (x^(i.val+1)) = 1 := min_eq_left (one_le_pow₀ hx)
  simp [he]

#print axioms sixRadiusCDF_small
#print axioms sixRadiusCDF_large
end
end ChapterSixVolume
