import MAISReLU
import MAISSparseUniform
import MAISClipping
import MAISO4SimplexEncoder
import MAISO4RowEfficiency

/-!
# Simplex clipping gain at the first O4 packing cap

The affine simplex row improves after clipping on a product box of known
sparse-uniform mass. This module isolates that comparison from the packing and
affine projection arguments needed for the full frontier theorem.
-/

open MeasureTheory Set
open scoped BigOperators Interval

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

private theorem coordinate_centered_mean {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    (∫ x, (x - (1 - S) / 2) ∂coordinateLaw S) = 0 := by
  rw [integral_coordinateLaw hS hS' (by fun_prop)]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_id,
    intervalIntegral.integral_const]
  simp only [sub_zero, one_smul]
  ring

private theorem coordinate_centered_square {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    (∫ x, (x - (1 - S) / 2) ^ 2 ∂coordinateLaw S) = variance S := by
  rw [integral_coordinateLaw hS hS' (by fun_prop)]
  convert mean_prediction_loss S using 1
  ring

private theorem coordinate_translated_square {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (c : ℝ) :
    (∫ x, (x - (1 - S) / 2 + c) ^ 2 ∂coordinateLaw S) = variance S + c ^ 2 := by
  letI := coordinateLaw_probability hS hS'
  have h : (fun x : ℝ => (x - (1 - S) / 2 + c) ^ 2) =
      fun x => ((x - (1 - S) / 2) ^ 2 + (2 * c) * (x - (1 - S) / 2)) + c ^ 2 := by
    funext x
    ring
  rw [h, integral_add (coordinate_integrable S (by fun_prop)) (integrable_const _),
    integral_add (coordinate_integrable S (by fun_prop)) (coordinate_integrable S (by fun_prop)),
    integral_const_mul, coordinate_centered_mean hS hS', coordinate_centered_square hS hS']
  simp

theorem integral_centered_sum_square {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (n : ℕ) :
    (∫ x, (∑ i : Fin n, (x i - (1 - S) / 2)) ^ 2 ∂inputLaw n S) =
      (n : ℝ) * variance S := by
  induction n with
  | zero => simp
  | succ n ih =>
      letI := inputLaw_probability n hS hS'
      rw [integral_split_coord hS hS' (0 : Fin (n + 1)) (by fun_prop)]
      have h (t : ℝ) (y : Fin n → ℝ) :
          (∑ i : Fin (n + 1), ((Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) 0 t y) i -
            (1 - S) / 2)) =
            (t - (1 - S) / 2) + ∑ i : Fin n, (y i - (1 - S) / 2) := by
        rw [Fin.sum_univ_succ, Fin.insertNth_zero']
        simp
      simp_rw [h, coordinate_translated_square hS hS']
      rw [integral_add (integrable_const _) (input_integrable hS hS' (by fun_prop)), ih]
      simp
      ring

theorem affine_simplex_loss {n : ℕ} {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    (∑ i : Fin (n + 1), ∫ x, (x i - simplexPrediction S i x) ^ 2 ∂inputLaw (n + 1) S) =
      variance S := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hrow (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
      x i - simplexPrediction S i x =
        (∑ j, (x j - (1 - S) / 2)) / ((n : ℝ) + 1) := by
    have hx := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
    rw [simplexPrediction, Finset.sum_sub_distrib, ← hx]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hmoment (i : Fin (n + 1)) :
      (∫ x, (x i - simplexPrediction S i x) ^ 2 ∂inputLaw (n + 1) S) =
        (n + 1 : ℝ) * variance S * (((n : ℝ) + 1) ^ 2)⁻¹ := by
    have heq : (fun x => (x i - simplexPrediction S i x) ^ 2) =
        fun x => (∑ j, (x j - (1 - S) / 2)) ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹ := by
      funext x
      rw [hrow, div_pow, div_eq_mul_inv]
    rw [heq, integral_mul_const, integral_centered_sum_square hS hS', Nat.cast_add, Nat.cast_one]
  simp_rw [hmoment]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp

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

private theorem clipped_simplex_loss_lt_variance_of_gain {n : ℕ} {S : ℝ}
    (hS : 0 ≤ S) (hS' : S ≤ 1)
    (hgain : 0 < ∑ i : Fin (n + 1),
      ∫ x, clippingSaving (x i) (simplexPrediction S i x) ∂inputLaw (n + 1) S) :
    (∑ i : Fin (n + 1), ∫ x, (x i - relu (simplexPrediction S i x)) ^ 2
      ∂inputLaw (n + 1) S) < variance S := by
  have h (i : Fin (n + 1)) :
      (∫ x, clippingSaving (x i) (simplexPrediction S i x) ∂inputLaw (n + 1) S) =
        (∫ x, (x i - simplexPrediction S i x) ^ 2 ∂inputLaw (n + 1) S) -
        (∫ x, (x i - relu (simplexPrediction S i x)) ^ 2 ∂inputLaw (n + 1) S) := by
    unfold clippingSaving
    apply integral_sub <;> apply input_integrable hS hS' <;>
      simp only [simplexPrediction, relu] <;> fun_prop
  simp_rw [h, Finset.sum_sub_distrib, affine_simplex_loss hS hS'] at hgain
  linarith

theorem clipped_simplex_loss_lt_variance {n : ℕ} (hn : 2 ≤ n) {S : ℝ}
    (hS : 0 ≤ S) (hS' : S < 1) :
    (∑ i : Fin (n + 1), ∫ x, (x i - relu (simplexPrediction S i x)) ^ 2
      ∂inputLaw (n + 1) S) < variance S := by
  have gain := simplex_clipping_gain hn hS hS'
  dsimp at gain
  exact clipped_simplex_loss_lt_variance_of_gain hS hS'.le (lt_of_lt_of_le gain.1 gain.2)

/-- With positive sparsity, the width-one simplex also has a strict clipping gain. -/
theorem clipped_simplex_loss_lt_variance_width_one {S : ℝ} (hS : 0 < S) (hS' : S < 1) :
    (∑ i : Fin 2, ∫ x, (x i - relu (simplexPrediction (n := 1) S i x)) ^ 2
      ∂inputLaw 2 S) < variance S := by
  apply clipped_simplex_loss_lt_variance_of_gain hS.le hS'.le
  let B : Set (Fin 2 → ℝ) :=
    Set.pi univ fun j => if j = 0 then {0} else Icc (1 - S / 2) 1
  have hB : MeasurableSet B := by
    apply MeasurableSet.pi Set.countable_univ
    intro j _
    split_ifs
    · exact measurableSet_singleton _
    · exact measurableSet_Icc
  have hzero : coordinateLaw S ({0} : Set ℝ) = ENNReal.ofReal S := by
    have hsub : ({0} : Set ℝ) ⊆ Icc 0 1 := singleton_subset_iff.mpr (by norm_num)
    rw [coordinateLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (by simp : (0 : ℝ) ∈ ({0} : Set ℝ)),
      Measure.restrict_apply (measurableSet_singleton (0 : ℝ)), Set.inter_eq_left.mpr hsub]
    simp
  have hhigh : coordinateLaw S (Icc (1 - S / 2) 1) =
      ENNReal.ofReal ((1 - S) * (S / 2)) := by
    have hnot : (0 : ℝ) ∉ Icc (1 - S / 2) 1 := fun hh => by linarith [hh.1]
    have hsub : Icc (1 - S / 2) 1 ⊆ Icc 0 1 := Icc_subset_Icc (by linarith) le_rfl
    rw [coordinateLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_of_notMem hnot,
      Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub, Real.volume_Icc]
    simp only [smul_eq_mul, mul_zero, zero_add]
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hS'.le)]
    congr 1
    ring
  let mass := S * ((1 - S) * (S / 2))
  have hmass_pos : 0 < mass := mul_pos hS (mul_pos (sub_pos.mpr hS') (by positivity))
  have hmass : inputLaw 2 S B = ENNReal.ofReal mass := by
    letI := coordinateLaw_finite S
    unfold B
    rw [inputLaw, Measure.pi_pi, Fin.prod_univ_two]
    simp [hzero, hhigh, mass, ENNReal.ofReal_mul hS.le]
  have hp (x : Fin 2 → ℝ) (hx : x ∈ B) :
      simplexPrediction (n := 1) S 0 x ≤ -(S / 4) := by
    have hsides := Set.mem_univ_pi.mp hx
    have hx0 : x 0 = 0 := by simpa [B] using hsides 0
    have hx1 : x 1 ∈ Icc (1 - S / 2) 1 := by simpa [B] using hsides 1
    have hsum : (∑ j ∈ Finset.univ.erase (0 : Fin 2), x j) = x 1 := by
      have h := Finset.sum_erase_add Finset.univ x (Finset.mem_univ (0 : Fin 2))
      rw [Fin.sum_univ_two] at h
      linarith
    unfold simplexPrediction
    rw [hsum, hx0]
    norm_num
    linarith [hx1.1]
  letI := inputLaw_probability 2 hS.le hS'.le
  have hrow : mass * (S / 4) ^ 2 ≤
      ∫ x, clippingSaving (x 0) (simplexPrediction (n := 1) S 0 x) ∂inputLaw 2 S := by
    have hg : Continuous (fun x : Fin 2 → ℝ =>
        clippingSaving (x 0) (simplexPrediction (n := 1) S 0 x)) := by
      unfold clippingSaving simplexPrediction relu
      fun_prop
    calc
      _ = ∫ x, B.indicator (fun _ => (S / 4) ^ 2) x ∂inputLaw 2 S := by
        rw [integral_indicator_const _ hB, measureReal_def, hmass,
          ENNReal.toReal_ofReal hmass_pos.le, smul_eq_mul]
      _ ≤ _ := by
        apply integral_mono_ae ((integrable_const _).indicator hB)
          (input_integrable hS.le hS'.le hg)
        filter_upwards [inputLaw_ae_unit 2 hS.le hS'.le] with x hx
        by_cases h : x ∈ B
        · rw [Set.indicator_of_mem h]
          exact clippingSaving_ge_sq_of_le_neg (hx.1 0) (by positivity) (hp x h)
        · rw [Set.indicator_of_notMem h]
          exact clippingSaving_nonneg (hx.1 0)
  have hother : 0 ≤
      ∫ x, clippingSaving (x 1) (simplexPrediction (n := 1) S 1 x) ∂inputLaw 2 S := by
    apply integral_nonneg_of_ae
    filter_upwards [inputLaw_ae_unit 2 hS.le hS'.le] with x hx
    exact clippingSaving_nonneg (hx.1 1)
  rw [Fin.sum_univ_two]
  exact add_pos_of_pos_of_nonneg
    (lt_of_lt_of_le (mul_pos hmass_pos (sq_pos_of_pos (by positivity))) hrow) hother

private theorem exists_capped_simplex_trial_of_loss {n : ℕ} (hn : 0 < n) {S : ℝ}
    (hl : (∑ i : Fin (n + 1), ∫ x,
      (x i - relu (simplexPrediction S i x)) ^ 2 ∂inputLaw (n + 1) S) < variance S) :
    ∃ W : Matrix (Fin n) (Fin (n + 1)) ℝ,
      (∀ i j, i ≠ j → |(W.transpose * W) i j| ≤
        (1 / (n : ℝ)) * Real.sqrt ((W.transpose * W) i i) * Real.sqrt ((W.transpose * W) j j)) ∧
      (∑ i : Fin (n + 1), ∫ x,
        (x i - relu ((1 - S) / 2 + ∑ j, (W.transpose * W) i j * x j)) ^ 2
        ∂inputLaw (n + 1) S) < variance S := by
  classical
  obtain ⟨W,hW⟩ := O4SimplexEncoder.exists_simplex_encoder n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : 0 < (n : ℝ) + 1 := by positivity
  have hdiag : 0 ≤ 1 - 1 / ((n : ℝ) + 1) :=
    sub_nonneg.mpr ((div_le_iff₀ hD).mpr (by linarith))
  refine ⟨W, ?_, ?_⟩
  · intro i j hij
    rw [hW i j, hW i i, hW j j]
    simp only [if_neg hij, if_true, zero_sub, abs_neg, abs_of_pos (one_div_pos.mpr hD)]
    rw [mul_assoc, ← sq, Real.sq_sqrt hdiag]
    apply le_of_eq
    field_simp
    ring
  · have hpred (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
        (1 - S) / 2 + ∑ j, (W.transpose * W) i j * x j = simplexPrediction S i x := by
      have hx := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
      have hid : (∑ j : Fin (n + 1), (if i = j then 1 else (0 : ℝ)) * x j) = x i := by
        simp [ite_mul]
      simp_rw [hW, sub_mul]
      rw [Finset.sum_sub_distrib, hid, ← Finset.mul_sum, ← hx, simplexPrediction]
      field_simp
      ring
    simpa only [hpred] using hl

/-- A width-`n` tied encoder stores `n+1` features below the one-drop loss. -/
theorem exists_capped_simplex_trial {n : ℕ} (hn : 2 ≤ n) {S : ℝ}
    (hS : 0 ≤ S) (hS' : S < 1) :
    ∃ W : Matrix (Fin n) (Fin (n + 1)) ℝ,
      (∀ i j, i ≠ j → |(W.transpose * W) i j| ≤
        (1 / (n : ℝ)) * Real.sqrt ((W.transpose * W) i i) * Real.sqrt ((W.transpose * W) j j)) ∧
      (∑ i : Fin (n + 1), ∫ x,
        (x i - relu ((1 - S) / 2 + ∑ j, (W.transpose * W) i j * x j)) ^ 2
        ∂inputLaw (n + 1) S) < variance S :=
  exists_capped_simplex_trial_of_loss (by omega) (clipped_simplex_loss_lt_variance hn hS hS')

theorem below_cap_loss_lower {n m : ℕ} (hn : 0 < n) {S c : ℝ}
    (hS : 0 ≤ S) (hS' : S ≤ 1) (hc : 0 ≤ c) (hsmall : c < (1 : ℝ) / n)
    (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (hcap : ∀ i j, i ≠ j → |∑ r, W r i * W r j| ≤
      c * Real.sqrt (O4RowEfficiency.columnNormSq W i) *
        Real.sqrt (O4RowEfficiency.columnNormSq W j)) :
    ((m - n : ℕ) : ℝ) * variance S ≤
      ∑ i : Fin m, ∫ x, (x i - relu (b i + ∑ j, (W.transpose * W) i j * x j)) ^ 2
        ∂inputLaw m S := by
  classical
  let active := Finset.univ.filter (fun i => 0 < O4RowEfficiency.columnNormSq W i)
  let missing := Finset.univ \ active
  let risk := fun i : Fin m => ∫ x, (x i - relu (b i + ∑ j, (W.transpose * W) i j * x j)) ^ 2
    ∂inputLaw m S
  have hactive : active.card ≤ n :=
    O4RowEfficiency.active_columns_le_below_first_cap hn W hc hsmall hcap
  have hm : missing.card = m - active.card := by
    simp [missing, Finset.card_sdiff]
  have hrow (i : Fin m) (hi : i ∈ missing) : variance S ≤ risk i := by
    have hnot : ¬ 0 < O4RowEfficiency.columnNormSq W i := by
      intro hpos
      apply (Finset.mem_sdiff.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpos⟩
    have hzero (r : Fin n) : W r i = 0 := by
      have hle : (W r i) ^ 2 ≤ O4RowEfficiency.columnNormSq W i :=
        Finset.single_le_sum (fun j _ => sq_nonneg (W j i)) (Finset.mem_univ r)
      exact sq_eq_zero_iff.mp (le_antisymm (hle.trans (le_of_not_gt hnot)) (sq_nonneg _))
    have hgram (j : Fin m) : (W.transpose * W) i j = 0 := by
      simp [Matrix.mul_apply, hzero]
    unfold risk
    simp only [hgram, zero_mul, Finset.sum_const_zero, add_zero]
    rw [marginal_integral hS hS' i (f := fun z => (z - relu (b i)) ^ 2) (by fun_prop)]
    have hfun : (fun x : ℝ => (x - relu (b i)) ^ 2) =
        fun x => (x - (1 - S) / 2 + ((1 - S) / 2 - relu (b i))) ^ 2 := by
      funext x
      ring
    rw [hfun, coordinate_translated_square hS hS']
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hv : 0 ≤ variance S := by
    unfold variance
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hS') (by positivity)) (by norm_num)
  have hcards : ((m - n : ℕ) : ℝ) ≤ (missing.card : ℝ) := by
    rw [hm]
    exact_mod_cast (Nat.sub_le_sub_left hactive m)
  calc
    _ ≤ (missing.card : ℝ) * variance S := mul_le_mul_of_nonneg_right hcards hv
    _ = ∑ i ∈ missing, variance S := by simp
    _ ≤ ∑ i ∈ missing, risk i := Finset.sum_le_sum fun i hi => hrow i hi
    _ ≤ ∑ i, risk i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
      integral_nonneg fun x => sq_nonneg _

noncomputable def tiedRisk {n m : ℕ} (S : ℝ) (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∫ x, (x i - relu (b i + ∑ j, (W.transpose * W) i j * x j)) ^ 2 ∂inputLaw m S

def gramCap {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (c : ℝ) : Prop :=
  ∀ i j, i ≠ j → |(W.transpose * W) i j| ≤
    c * Real.sqrt ((W.transpose * W) i i) * Real.sqrt ((W.transpose * W) j j)

theorem gramCap_iff_columns {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (c : ℝ) :
    gramCap W c ↔ ∀ i j, i ≠ j → |∑ r, W r i * W r j| ≤
      c * Real.sqrt (O4RowEfficiency.columnNormSq W i) *
        Real.sqrt (O4RowEfficiency.columnNormSq W j) := by
  simp only [gramCap, Matrix.mul_apply, Matrix.transpose_apply,
    O4RowEfficiency.columnNormSq, pow_two]

theorem pad_zero_column {n m : ℕ} {S c : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (hc : 0 ≤ c)
    (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (hcap : gramCap W c) :
    ∃ U : Matrix (Fin n) (Fin (m + 1)) ℝ, ∃ a : Fin (m + 1) → ℝ,
      gramCap U c ∧ tiedRisk S U a = tiedRisk S W b + variance S := by
  letI := coordinateLaw_probability hS hS'
  let U : Matrix (Fin n) (Fin (m + 1)) ℝ := fun r => Fin.cons 0 (W r)
  let a : Fin (m + 1) → ℝ := Fin.cons ((1 - S) / 2) b
  have hz (j : Fin (m + 1)) : (U.transpose * U) 0 j = 0 := by
    simp [Matrix.mul_apply, U]
  have hz' (i : Fin (m + 1)) : (U.transpose * U) i 0 = 0 := by
    simp [Matrix.mul_apply, U]
  have hsucc (i j : Fin m) : (U.transpose * U) i.succ j.succ = (W.transpose * W) i j := by
    simp [Matrix.mul_apply, U]
  refine ⟨U, a, ?_, ?_⟩
  · intro i j hij
    refine Fin.cases ?_ (fun i => ?_) i hij
    · intro _
      rw [hz, abs_zero]
      positivity
    · intro hij
      refine Fin.cases ?_ (fun j => ?_) j hij
      · intro _
        rw [hz', abs_zero]
        positivity
      · intro h
        simp only [hsucc]
        exact hcap i j (fun heq => h (congrArg Fin.succ heq))
  · unfold tiedRisk
    rw [Fin.sum_univ_succ]
    have hfirst : (∫ x, (x 0 - relu (a 0 + ∑ j, (U.transpose * U) 0 j * x j)) ^ 2
        ∂inputLaw (m + 1) S) = variance S := by
      have hmean : 0 ≤ (1 - S) / 2 := by linarith
      simp only [a, Fin.cons_zero, hz, zero_mul, Finset.sum_const_zero, add_zero,
        relu, max_eq_right hmean]
      rw [marginal_integral hS hS' (0 : Fin (m + 1))
        (f := fun z => (z - (1 - S) / 2) ^ 2) (by fun_prop), coordinate_centered_square hS hS']
    have hrest (i : Fin m) :
        (∫ x, (x i.succ - relu (a i.succ + ∑ j, (U.transpose * U) i.succ j * x j)) ^ 2
          ∂inputLaw (m + 1) S) =
        (∫ x, (x i - relu (b i + ∑ j, (W.transpose * W) i j * x j)) ^ 2 ∂inputLaw m S) := by
      rw [integral_split_coord hS hS' 0 (by unfold relu; fun_prop)]
      simp [Fin.insertNth_zero', a, Fin.sum_univ_succ, hz', hsucc]
    simp_rw [hfirst, hrest]
    ring

private theorem exists_general_capped_simplex_trial_of_base {n m : ℕ} (hm : n < m)
    {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    (hbase : ∃ W : Matrix (Fin n) (Fin (n + 1)) ℝ, ∃ b : Fin (n + 1) → ℝ,
      gramCap W (1 / (n : ℝ)) ∧ tiedRisk S W b < variance S) :
    ∃ W : Matrix (Fin n) (Fin m) ℝ, ∃ b : Fin m → ℝ,
      gramCap W (1 / (n : ℝ)) ∧ tiedRisk S W b < ((m - n : ℕ) : ℝ) * variance S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show n + 1 ≤ m by omega)
  clear hm
  induction k with
  | zero =>
      simpa using hbase
  | succ k ih =>
      obtain ⟨W,b,hcap,hl⟩ := ih
      obtain ⟨U,a,hcapU,hU⟩ := pad_zero_column hS hS' (by positivity) W b hcap
      refine ⟨U,a,hcapU,?_⟩
      have hcount : ((n + 1 + (k + 1) - n : ℕ) : ℝ) =
          ((n + 1 + k - n : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show n + 1 + (k + 1) - n = (n + 1 + k - n) + 1 by omega)
      rw [hU, hcount]
      linarith

theorem exists_general_capped_simplex_trial {n m : ℕ} (hn : 2 ≤ n) (hm : n < m)
    {S : ℝ} (hS : 0 ≤ S) (hS' : S < 1) :
    ∃ W : Matrix (Fin n) (Fin m) ℝ, ∃ b : Fin m → ℝ,
      gramCap W (1 / (n : ℝ)) ∧ tiedRisk S W b < ((m - n : ℕ) : ℝ) * variance S := by
  apply exists_general_capped_simplex_trial_of_base hm hS hS'.le
  obtain ⟨W,hcap,hl⟩ := exists_capped_simplex_trial hn hS hS'
  exact ⟨W, (fun _ => (1 - S) / 2), hcap, hl⟩

theorem exists_orthogonal_baseline {n m : ℕ} (hm : n ≤ m) {S c : ℝ}
    (hS : 0 ≤ S) (hS' : S ≤ 1) (hc : 0 ≤ c) :
    ∃ W : Matrix (Fin n) (Fin m) ℝ, ∃ b : Fin m → ℝ,
      gramCap W c ∧ tiedRisk S W b = ((m - n : ℕ) : ℝ) * variance S := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero =>
      let W : Matrix (Fin n) (Fin n) ℝ := 1
      have hG : W.transpose * W = 1 := by simp [W]
      have hC : gramCap W c := by
        intro i j hij
        rw [hG]
        simp [hij, hc]
      refine ⟨W,(fun _ => 0),hC,?_⟩
      have hs (i : Fin n) (x : Fin n → ℝ) : (∑ j, (W.transpose * W) i j * x j) = x i := by
        simp [hG, Matrix.one_apply, ite_mul]
      have hint (i : Fin n) : (∫ x, (x i - relu (x i)) ^ 2 ∂inputLaw n S) = 0 := by
        calc
          _ = ∫ _ : Fin n → ℝ, (0 : ℝ) ∂inputLaw n S := by
            apply integral_congr_ae
            filter_upwards [inputLaw_ae_unit n hS hS'] with x hx
            have hxi : 0 ≤ x i := hx.1 i
            simp [relu, hxi]
          _ = 0 := by simp
      simp [tiedRisk, hs, hint]
  | succ k ih =>
      obtain ⟨W,b,hcap,hl⟩ := ih
      obtain ⟨U,a,hcapU,hU⟩ := pad_zero_column hS hS' hc W b hcap
      refine ⟨U,a,hcapU,?_⟩
      have hcount : ((n + (k + 1) - n : ℕ) : ℝ) = ((n + k - n : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show n + (k + 1) - n = (n + k - n) + 1 by omega)
      rw [hU, hl, hcount]
      ring

def attainableRisk (m n : ℕ) (S c : ℝ) : Set ℝ :=
  {z | ∃ W : Matrix (Fin n) (Fin m) ℝ, ∃ b : Fin m → ℝ,
    gramCap W c ∧ z = tiedRisk S W b}

noncomputable def frontier (m n : ℕ) (S c : ℝ) : ℝ := sInf (attainableRisk m n S c)

private theorem attainableRisk_bddBelow (m n : ℕ) (S c : ℝ) : BddBelow (attainableRisk m n S c) := by
  refine ⟨0,?_⟩
  rintro z ⟨W,b,_,rfl⟩
  exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem frontier_eq_below_first_cap {m n : ℕ} (hn : 0 < n) (hm : n ≤ m)
    {S c : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (hc : 0 ≤ c) (hsmall : c < (1 : ℝ) / n) :
    frontier m n S c = ((m - n : ℕ) : ℝ) * variance S := by
  obtain ⟨W,b,hcap,hl⟩ := exists_orthogonal_baseline hm hS hS' hc
  have hmem : ((m - n : ℕ) : ℝ) * variance S ∈ attainableRisk m n S c :=
    ⟨W,b,hcap,hl.symm⟩
  refine le_antisymm (csInf_le (attainableRisk_bddBelow m n S c) hmem) ?_
  refine le_csInf ⟨_,hmem⟩ ?_
  rintro z ⟨U,a,hU,rfl⟩
  exact below_cap_loss_lower hn hS hS' hc hsmall U a ((gramCap_iff_columns U c).mp hU)

theorem frontier_lt_at_first_cap {m n : ℕ} (hn : 2 ≤ n) (hm : n < m)
    {S : ℝ} (hS : 0 ≤ S) (hS' : S < 1) :
    frontier m n S (1 / (n : ℝ)) < ((m - n : ℕ) : ℝ) * variance S := by
  obtain ⟨W,b,hcap,hl⟩ := exists_general_capped_simplex_trial hn hm hS hS'
  exact lt_of_le_of_lt (csInf_le (attainableRisk_bddBelow m n S _) ⟨W,b,hcap,rfl⟩) hl

/-- At the cap `1`, width one strictly improves on the loss of dropping all but one feature. -/
theorem frontier_lt_at_first_cap_width_one {m : ℕ} (hm : 1 < m)
    {S : ℝ} (hS : 0 < S) (hS' : S < 1) :
    frontier m 1 S 1 < ((m - 1 : ℕ) : ℝ) * variance S := by
  have hbase : ∃ W : Matrix (Fin 1) (Fin 2) ℝ, ∃ b : Fin 2 → ℝ,
      gramCap W (1 / ((1 : ℕ) : ℝ)) ∧ tiedRisk S W b < variance S := by
    obtain ⟨W,hcap,hl⟩ := exists_capped_simplex_trial_of_loss (n := 1) (by decide)
      (clipped_simplex_loss_lt_variance_width_one hS hS')
    exact ⟨W, (fun _ => (1 - S) / 2), hcap, hl⟩
  obtain ⟨W,b,hcap,hl⟩ := exists_general_capped_simplex_trial_of_base hm hS.le hS'.le hbase
  have hmem : tiedRisk S W b ∈ attainableRisk m 1 S 1 :=
    ⟨W,b,by simpa using hcap,rfl⟩
  exact lt_of_le_of_lt (csInf_le (attainableRisk_bddBelow m 1 S 1) hmem) hl

theorem frontier_antitone {m n : ℕ} (hm : n ≤ m) {S c d : ℝ}
    (hS : 0 ≤ S) (hS' : S ≤ 1) (hc : 0 ≤ c) (hcd : c ≤ d) :
    frontier m n S d ≤ frontier m n S c := by
  obtain ⟨W,b,hcap,_⟩ := exists_orthogonal_baseline hm hS hS' hc
  refine csInf_le_csInf (attainableRisk_bddBelow m n S d) ⟨_,W,b,hcap,rfl⟩ ?_
  rintro _ ⟨U,a,hU,rfl⟩
  refine ⟨U,a,?_,rfl⟩
  intro i j hij
  exact (hU i j hij).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcd (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

/-- Coincidence with the unrestricted optimum requires at least the first cap. -/
theorem first_cap_le_of_eq_unrestricted {m n : ℕ} (hn : 2 ≤ n) (hm : n < m)
    {S c : ℝ} (hS : 0 ≤ S) (hS' : S < 1) (hc : 0 ≤ c)
    (heq : frontier m n S c = frontier m n S 1) : (1 : ℝ) / n ≤ c := by
  by_contra h
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcap : (1 : ℝ) / n ≤ 1 := (div_le_iff₀ hnR).mpr (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    simpa using this)
  have hplateau := frontier_eq_below_first_cap (show 0 < n by omega) hm.le hS hS'.le hc
    (lt_of_not_ge h)
  have hmono := frontier_antitone hm.le hS hS'.le (by positivity) hcap
  have hgap := lt_of_le_of_lt hmono (frontier_lt_at_first_cap hn hm hS hS')
  exact (ne_of_lt hgap) (heq.symm.trans hplateau)

/-- With width one and at least two features, the unrestricted optimum is reached only at `1`. -/
theorem frontier_eq_unrestricted_width_one_iff {m : ℕ} (hm : 1 < m) {S c : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    frontier m 1 S c = frontier m 1 S 1 ↔ c = 1 := by
  constructor
  · intro heq
    apply le_antisymm hc'
    by_contra! hlt
    have hplateau := frontier_eq_below_first_cap (n := 1) (by decide) hm.le hS.le hS'.le hc
      (by simpa using hlt)
    exact (ne_of_lt (frontier_lt_at_first_cap_width_one hm hS hS'))
      (heq.symm.trans hplateau)
  · rintro rfl
    rfl

#print axioms simplex_clipping_gain
#print axioms affine_simplex_loss
#print axioms clipped_simplex_loss_lt_variance
#print axioms clipped_simplex_loss_lt_variance_width_one
#print axioms exists_capped_simplex_trial
#print axioms below_cap_loss_lower
#print axioms pad_zero_column
#print axioms exists_general_capped_simplex_trial
#print axioms exists_orthogonal_baseline
#print axioms frontier_eq_below_first_cap
#print axioms frontier_lt_at_first_cap
#print axioms frontier_lt_at_first_cap_width_one
#print axioms first_cap_le_of_eq_unrestricted
#print axioms frontier_eq_unrestricted_width_one_iff

end MAIS.O4FirstCap
