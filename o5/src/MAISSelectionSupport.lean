module

public import MAISDecay
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Finite spectral certificates for MAIS O5

The spectral estimate uses the regular-character expansion as an input. The
activation and output profiles in the ReLU witness are explicit on every finite group.
-/

open ComplexConjugate Finset
open scoped BigOperators

namespace MAIS.SelectionSupport

noncomputable section

theorem exists_weight_gt_of_weighted_sum
    {ι : Type*} (s : Finset ι) (dimension : ι → ℕ)
    (pairing : ι → ℂ) (weight : ι → ℝ) {scale threshold : ℝ}
    (hscale : 0 ≤ scale)
    (hpairing : ∀ i ∈ s, ‖pairing i‖ ≤ scale * weight i)
    (hmargin : scale * threshold * (∑ i ∈ s, (dimension i : ℝ)) <
      ∑ i ∈ s, (dimension i : ℝ) * (pairing i).re) :
    ∃ i ∈ s, threshold < weight i := by
  by_contra! hall
  apply hmargin.not_ge
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_comm (dimension i : ℝ)]
  exact mul_le_mul_of_nonneg_right
    ((Complex.re_le_norm (pairing i)).trans ((hpairing i hi).trans
      (mul_le_mul_of_nonneg_left (hall i hi) hscale))) (Nat.cast_nonneg _)

/-- The O5 weight of a conjugation class from pairings with characters of unit norm
in the uniform inner product. `scale` is the norm of the centered logit tensor. -/
def classWeight {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (classOf : ι → κ) (pairing : ι → ℂ) (scale : ℝ) (k : κ) : ℝ :=
  Real.sqrt (∑ i ∈ univ.filter (fun i => classOf i = k), (‖pairing i‖ / scale) ^ 2)

theorem pairing_le_classWeight {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (classOf : ι → κ) (pairing : ι → ℂ) {scale : ℝ} (hscale : 0 < scale) (i : ι) :
    ‖pairing i‖ ≤ scale * classWeight classOf pairing scale (classOf i) := by
  classical
  rw [mul_comm scale, ← div_le_iff₀ hscale]
  unfold classWeight
  have hi : i ∈ univ.filter (fun j => classOf j = classOf i) := by simp
  calc
    ‖pairing i‖ / scale = Real.sqrt ((‖pairing i‖ / scale) ^ 2) :=
      (Real.sqrt_sq (div_nonneg (norm_nonneg _) hscale.le)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (single_le_sum (fun j _ => sq_nonneg (‖pairing j‖ / scale)) hi)

section Group

variable {G : Type*} [Group G] [Fintype G]

def correctLabelAverage (logits : G → G → G → ℝ) : ℝ :=
  (∑ a, ∑ b, logits a b (a * b)) / (Fintype.card G : ℝ) ^ 2

def characterPairing (logits : G → G → G → ℝ) (character : G → ℂ) : ℂ :=
  (∑ a, ∑ b, ∑ c, (logits a b c : ℂ) * conj (character (a * b * c⁻¹))) /
    (Fintype.card G : ℂ) ^ 3

theorem correctLabelAverage_eq_character_sum {ι : Type*} [Fintype ι] [DecidableEq G]
    (logits : G → G → G → ℝ) (dimension : ι → ℕ) (character : ι → G → ℂ)
    (hcenter : ∀ a b, ∑ c, logits a b c = 0)
    (hcharacter : ∀ x, (∑ i, (dimension i : ℝ) * (character i x).re) =
      (if x = 1 then (Fintype.card G : ℝ) else 0) - 1) :
    correctLabelAverage logits = ∑ i, (dimension i : ℝ) * (characterPairing logits (character i)).re := by
  let g : ℝ := Fintype.card G
  have hg : g ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  change ∀ x, (∑ i, (dimension i : ℝ) * (character i x).re) =
    (if x = 1 then g else 0) - 1 at hcharacter
  have hrow (a b : G) :
      (∑ c, logits a b c * ((if a * b * c⁻¹ = 1 then g else 0) - 1)) =
        g * logits a b (a * b) := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, hcenter, sub_zero, mul_inv_eq_one]
    rw [sum_eq_single (a * b)]
    · simp [mul_comm]
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  have hpairing (i : ι) : (characterPairing logits (character i)).re =
      (∑ a, ∑ b, ∑ c, logits a b c * (character i (a * b * c⁻¹)).re) / g ^ 3 := by
    unfold characterPairing
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re]
    simp [Complex.re_sum, Complex.mul_re, g]
  have htable :
      (∑ i, (dimension i : ℝ) * ∑ a, ∑ b, ∑ c, logits a b c * (character i (a * b * c⁻¹)).re) =
        ∑ a, ∑ b, ∑ c, logits a b c * ∑ i, (dimension i : ℝ) * (character i (a * b * c⁻¹)).re := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp_rw [hpairing, ← mul_div_assoc, ← sum_div]
  rw [htable]
  simp_rw [hcharacter, hrow, ← mul_sum]
  unfold correctLabelAverage
  change (∑ a, ∑ b, logits a b (a * b)) / g ^ 2 =
    g * (∑ a, ∑ b, logits a b (a * b)) / g ^ 3
  field_simp

/-- A centered table whose correct-label average exceeds the total dimension
times its norm times the threshold has a class strictly above that threshold. -/
theorem exists_classWeight_gt_of_correctLabelAverage {ι κ : Type*} [Fintype ι]
    [DecidableEq κ] [DecidableEq G] (logits : G → G → G → ℝ) (dimension : ι → ℕ)
    (character : ι → G → ℂ) (classOf : ι → κ) {scale threshold : ℝ} (hscale : 0 < scale)
    (hcenter : ∀ a b, ∑ c, logits a b c = 0)
    (hcharacter : ∀ x, (∑ i, (dimension i : ℝ) * (character i x).re) =
      (if x = 1 then (Fintype.card G : ℝ) else 0) - 1)
    (hmargin : scale * threshold * (∑ i, (dimension i : ℝ)) < correctLabelAverage logits) :
    ∃ k, threshold < classWeight classOf (fun i => characterPairing logits (character i)) scale k := by
  rw [correctLabelAverage_eq_character_sum logits dimension character hcenter hcharacter] at hmargin
  let pairing (i : ι) := characterPairing logits (character i)
  let weight (i : ι) := classWeight classOf pairing scale (classOf i)
  have hpairing (i : ι) : ‖pairing i‖ ≤ scale * weight i :=
    pairing_le_classWeight classOf pairing hscale i
  obtain ⟨i, _, hi⟩ := exists_weight_gt_of_weighted_sum univ dimension pairing weight
    hscale.le (fun i _ => hpairing i) hmargin
  exact ⟨classOf i, hi⟩

variable [DecidableEq G]

def spikeInput (a : G) : ℝ := if a = 1 then 1 else -1

def spikeOutput (c : G) : ℝ := if c = 1 then 1 else 0

omit [Fintype G] in
theorem relu_spike_gate (a b : G) :
    max 0 (spikeInput a + spikeInput b) = if a = 1 ∧ b = 1 then 2 else 0 := by
  by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> norm_num [spikeInput, ha, hb]

theorem relu_spike_correlation :
    Decay.correlation (spikeInput : G → ℝ) spikeInput spikeOutput =
      2 * (1 - 1 / (Fintype.card G : ℝ)) / (Fintype.card G : ℝ) ^ 2 := by
  have hmean : Decay.mean (spikeOutput : G → ℝ) = 1 / Fintype.card G := by
    simp [Decay.mean, spikeOutput]
  unfold Decay.correlation
  congr 1
  simp_rw [relu_spike_gate, mul_ite, mul_zero]
  simp [hmean, Decay.center, spikeOutput, ite_and, mul_comm]

theorem relu_spike_correlation_pos [Nontrivial G] :
    0 < Decay.correlation (spikeInput : G → ℝ) spikeInput spikeOutput := by
  have hg : (1 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.one_lt_card
  have hgpos : (0 : ℝ) < Fintype.card G := zero_lt_one.trans hg
  rw [relu_spike_correlation]
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr ((div_lt_one hgpos).mpr hg))) (pow_pos hgpos _)

theorem relu_spike_parameterSqNorm :
    Decay.parameterSqNorm (spikeInput : G → ℝ) spikeInput spikeOutput =
      2 * (Fintype.card G : ℝ) + 1 := by
  have hinput (a : G) : spikeInput a ^ 2 = 1 := by
    by_cases ha : a = 1 <;> norm_num [spikeInput, ha]
  have houtput (a : G) : spikeOutput a ^ 2 = spikeOutput a := by
    by_cases ha : a = 1 <;> norm_num [spikeOutput, ha]
  simp only [Decay.parameterSqNorm, Decay.sqNorm, hinput, houtput]
  simp [spikeOutput, two_mul]

end Group

/-- Sign of the normalized ReLU loss derivative on or above the barrier `-a`. -/
theorem normalized_loss_derivative_nonpos
    {decay a loss radialSlope radiusSq angularSpeedSq : ℝ}
    (ha : a ≤ decay) (hbarrier : -a ≤ loss) (hslope : 0 ≤ radialSlope)
    (hradius : 0 ≤ radiusSq) (hspeed : 0 ≤ angularSpeedSq) :
    -angularSpeedSq + radialSlope * (-4 * radiusSq * (decay + loss + radiusSq * radialSlope)) ≤ 0 := by
  have hpenaltyLoss : 0 ≤ decay + loss := by linarith
  have htotal : 0 ≤ decay + loss + radiusSq * radialSlope :=
    add_nonneg hpenaltyLoss (mul_nonneg hradius hslope)
  have hradialRate : -4 * radiusSq * (decay + loss + radiusSq * radialSlope) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hradius) htotal
  exact add_nonpos (neg_nonpos.mpr hspeed) (mul_nonpos_of_nonneg_of_nonpos hslope hradialRate)

end

end MAIS.SelectionSupport

#print axioms MAIS.SelectionSupport.exists_weight_gt_of_weighted_sum
#print axioms MAIS.SelectionSupport.pairing_le_classWeight
#print axioms MAIS.SelectionSupport.correctLabelAverage_eq_character_sum
#print axioms MAIS.SelectionSupport.exists_classWeight_gt_of_correctLabelAverage
#print axioms MAIS.SelectionSupport.relu_spike_gate
#print axioms MAIS.SelectionSupport.relu_spike_correlation
#print axioms MAIS.SelectionSupport.relu_spike_correlation_pos
#print axioms MAIS.SelectionSupport.relu_spike_parameterSqNorm
#print axioms MAIS.SelectionSupport.normalized_loss_derivative_nonpos
