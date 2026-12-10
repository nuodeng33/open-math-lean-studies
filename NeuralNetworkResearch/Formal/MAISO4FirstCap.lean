import MAISReLU
import MAISSparseUniform

/-!
# Simplex clipping gain at the first O4 packing cap

The affine simplex row improves after clipping on a product box of known
sparse-uniform mass. This module isolates that comparison from the packing and
affine projection arguments needed for the full frontier theorem.
-/

open MeasureTheory Set
open scoped BigOperators

namespace MAIS.O4FirstCap

open SparseUniform

noncomputable section

/-- The squared-error saving when a scalar prediction is rectified. -/
def clippingSaving (x p : ℝ) : ℝ := (x - p) ^ 2 - (x - relu p) ^ 2

theorem clippingSaving_ge_sq_of_le_neg {x p d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d)
    (hp : p ≤ -d) : d ^ 2 ≤ clippingSaving x p := by
  have hp0 : p ≤ 0 := by linarith
  have hsq : d ^ 2 ≤ (-p) ^ 2 := by
    exact sq_le_sq' (by linarith) (by linarith)
  rw [clippingSaving, relu, max_eq_left hp0, sub_zero]
  nlinarith [mul_nonneg hx (neg_nonneg.mpr hp0)]

theorem clippingSaving_nonneg {x p : ℝ} (hx : 0 ≤ x) : 0 ≤ clippingSaving x p := by
  by_cases hp : 0 ≤ p
  · simp [clippingSaving, relu, max_eq_right hp]
  · simpa using clippingSaving_ge_sq_of_le_neg hx (d := 0) le_rfl
      (by simpa using le_of_not_ge hp)

/-- The preactivation of row `i` in the centered affine simplex model. -/
def simplexPrediction {n : ℕ} (S : ℝ) (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  (1 - S) / 2 + ((n : ℝ) * x i - ∑ j ∈ Finset.univ.erase i, x j) / ((n : ℝ) + 1)

def deficit (n : ℕ) (S : ℝ) : ℝ :=
  7 * (n : ℝ) / (8 * ((n : ℝ) + 1)) - (1 - S) / 2

theorem deficit_pos {n : ℕ} (hn : 2 ≤ n) {S : ℝ} (hS : 0 ≤ S) :
    0 < deficit n S := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hbound : (7 : ℝ) / 12 ≤ 7 * (n : ℝ) / (8 * ((n : ℝ) + 1)) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith
  unfold deficit
  linarith

private def clippingSides {n : ℕ} (i j : Fin (n + 1)) : Set ℝ :=
  if j = i then Icc 0 (1 / 16) else Icc (15 / 16) 1

/-- The own coordinate is small and all other coordinates are near one. -/
def clippingBox {n : ℕ} (i : Fin (n + 1)) : Set (Fin (n + 1) → ℝ) :=
  Set.pi univ (clippingSides i)

private theorem clippingSides_measurable {n : ℕ} (i j : Fin (n + 1)) :
    MeasurableSet (clippingSides i j) := by
  by_cases hj : j = i <;> simp [clippingSides, hj, measurableSet_Icc]

theorem clippingBox_measurable {n : ℕ} (i : Fin (n + 1)) :
    MeasurableSet (clippingBox i) :=
  MeasurableSet.pi Set.countable_univ fun j _ => clippingSides_measurable i j

theorem simplexPrediction_le_neg_deficit {n : ℕ} (S : ℝ) (i : Fin (n + 1))
    {x : Fin (n + 1) → ℝ} (hx : x ∈ clippingBox i) :
    simplexPrediction S i x ≤ -deficit n S := by
  have hsides := Set.mem_univ_pi.mp hx
  have hsmall : x i ≤ 1 / 16 := by
    have hi : x i ∈ Icc (0 : ℝ) (1 / 16) := by simpa [clippingSides] using hsides i
    exact hi.2
  have hsum : (n : ℝ) * (15 / 16) ≤ ∑ j ∈ Finset.univ.erase i, x j := by
    calc
      _ = ∑ _j ∈ Finset.univ.erase i, (15 / 16 : ℝ) := by
        simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj => by
        have hji := Finset.ne_of_mem_erase hj
        have hs : x j ∈ Icc (15 / 16 : ℝ) 1 := by simpa [clippingSides, hji] using hsides j
        exact hs.1
  have hmul := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hdiff : (n : ℝ) * x i - ∑ j ∈ Finset.univ.erase i, x j ≤ -7 * (n : ℝ) / 8 := by
    linarith
  calc
    simplexPrediction S i x ≤ (1 - S) / 2 + (-7 * (n : ℝ) / 8) / ((n : ℝ) + 1) :=
      add_le_add_left (div_le_div_of_nonneg_right hdiff (by positivity)) _
    _ = -deficit n S := by
      unfold deficit
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring

private theorem coordinate_low {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    coordinateLaw S (Icc 0 (1 / 16)) = ENNReal.ofReal (S + (1 - S) / 16) := by
  have hzero : (0 : ℝ) ∈ Icc 0 (1 / 16) := by norm_num
  have hsub : Icc (0 : ℝ) (1 / 16) ⊆ Icc 0 1 :=
    Icc_subset_Icc le_rfl (by norm_num)
  rw [coordinateLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem hzero, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr hsub, Real.volume_Icc]
  simp only [smul_eq_mul, mul_one, sub_zero]
  have hq := sub_nonneg.mpr hS'
  rw [← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_add hS (mul_nonneg hq (by norm_num))]
  congr 1
  ring

private theorem coordinate_high {S : ℝ} (hS' : S ≤ 1) :
    coordinateLaw S (Icc (15 / 16) 1) = ENNReal.ofReal ((1 - S) / 16) := by
  have hzero : (0 : ℝ) ∉ Icc (15 / 16) 1 := by norm_num
  have hsub : Icc (15 / 16 : ℝ) 1 ⊆ Icc 0 1 :=
    Icc_subset_Icc (by norm_num) le_rfl
  rw [coordinateLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_of_notMem hzero,
    Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub, Real.volume_Icc]
  simp only [smul_eq_mul, mul_zero, zero_add]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hS')]
  congr 1
  ring

theorem clippingBox_mass {n : ℕ} (i : Fin (n + 1)) {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    inputLaw (n + 1) S (clippingBox i) =
      ENNReal.ofReal ((S + (1 - S) / 16) * ((1 - S) / 16) ^ n) := by
  letI := coordinateLaw_finite S
  rw [inputLaw, clippingBox, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun j => coordinateLaw S (clippingSides i j))
      (Finset.mem_univ i)]
  have hprod : ∏ j ∈ Finset.univ.erase i, coordinateLaw S (clippingSides i j) =
      ENNReal.ofReal ((1 - S) / 16) ^ n := by
    calc
      _ = ∏ _j ∈ Finset.univ.erase i, ENNReal.ofReal ((1 - S) / 16) := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [clippingSides, Finset.ne_of_mem_erase hj, coordinate_high hS']
      _ = _ := by simp
  rw [hprod]
  have hlow : clippingSides i i = Icc 0 (1 / 16) := by simp [clippingSides]
  have hq : 0 ≤ (1 - S) / 16 := div_nonneg (sub_nonneg.mpr hS') (by norm_num)
  rw [hlow, coordinate_low hS hS', ← ENNReal.ofReal_pow hq,
    ← ENNReal.ofReal_mul (add_nonneg hS hq)]

theorem integral_row_clippingSaving_lower {n : ℕ} (hn : 2 ≤ n) (i : Fin (n + 1))
    {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    (S + (1 - S) / 16) * ((1 - S) / 16) ^ n * deficit n S ^ 2 ≤
      ∫ x, clippingSaving (x i) (simplexPrediction S i x) ∂inputLaw (n + 1) S := by
  letI := inputLaw_probability (n + 1) hS hS'
  have hg : Continuous (fun x => clippingSaving (x i) (simplexPrediction S i x)) := by
    unfold clippingSaving simplexPrediction relu
    fun_prop
  have hq : 0 ≤ (1 - S) / 16 := div_nonneg (sub_nonneg.mpr hS') (by norm_num)
  have hmeasure : 0 ≤ (S + (1 - S) / 16) * ((1 - S) / 16) ^ n :=
    mul_nonneg (add_nonneg hS hq) (pow_nonneg hq _)
  calc
    _ = ∫ x, (clippingBox i).indicator (fun _ => deficit n S ^ 2) x ∂inputLaw (n + 1) S := by
      rw [integral_indicator_const _ (clippingBox_measurable i), measureReal_def,
        clippingBox_mass i hS hS', ENNReal.toReal_ofReal hmeasure, smul_eq_mul]
    _ ≤ _ := by
      apply integral_mono_ae ((integrable_const _).indicator (clippingBox_measurable i))
        (input_integrable hS hS' hg)
      filter_upwards [inputLaw_ae_unit (n + 1) hS hS'] with x hx
      have hxi : 0 ≤ x i := hx.1 i
      by_cases he : x ∈ clippingBox i
      · rw [Set.indicator_of_mem he]
        exact clippingSaving_ge_sq_of_le_neg hxi (deficit_pos hn hS).le
          (simplexPrediction_le_neg_deficit S i he)
      · rw [Set.indicator_of_notMem he]
        exact clippingSaving_nonneg hxi

/-- The sum of the guaranteed savings across the stored simplex rows. -/
theorem simplex_clipping_gain {n : ℕ} (hn : 2 ≤ n) {S : ℝ} (hS : 0 ≤ S) (hS' : S < 1) :
    let Δ := ((n : ℝ) + 1) * ((S + (1 - S) / 16) * ((1 - S) / 16) ^ n * deficit n S ^ 2)
    0 < Δ ∧ Δ ≤ ∑ i : Fin (n + 1),
      ∫ x, clippingSaving (x i) (simplexPrediction S i x) ∂inputLaw (n + 1) S := by
  dsimp
  constructor
  · have hq : 0 < (1 - S) / 16 := div_pos (sub_pos.mpr hS') (by norm_num)
    have hdeficit := deficit_pos hn hS
    exact mul_pos (by positivity) (mul_pos
      (mul_pos (add_pos_of_nonneg_of_pos hS hq) (pow_pos hq _)) (sq_pos_of_pos hdeficit))
  · calc
      _ = ∑ _i : Fin (n + 1), (S + (1 - S) / 16) * ((1 - S) / 16) ^ n * deficit n S ^ 2 := by
        simp [Nat.cast_add, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => integral_row_clippingSaving_lower hn i hS hS'.le

end

#print axioms simplex_clipping_gain

end MAIS.O4FirstCap
