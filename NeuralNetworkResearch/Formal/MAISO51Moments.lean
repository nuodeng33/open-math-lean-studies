import MAISO51Global

/-!
# O51: exact moments of the clipped affine rows

The integration formulas are stated for all nonzero slopes, so their use does
not distinguish interior points from clipping ties.
-/

open MeasureTheory Set
open scoped Interval Topology
open MAIS.PhaseSymmetry MAIS.O51Global

namespace MAIS.O51Moments

noncomputable section

private theorem continuous_relu : Continuous relu := by
  unfold relu
  fun_prop

attribute [local fun_prop] continuous_relu

private theorem integral_relu_pow_of_le (n : ℕ) (hn : 0 < n) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, relu x ^ n) = (relu b ^ (n + 1) - relu a ^ (n + 1)) / (n + 1 : ℝ) := by
  have hcont : Continuous (fun x => relu x ^ n) := continuous_relu.pow n
  have hn' : n ≠ 0 := Nat.ne_of_gt hn
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := ha.trans hab
    rw [intervalIntegral.integral_congr (g := fun x => x ^ n) (fun x hx => by
      rw [uIcc_of_le hab] at hx
      have hx' : 0 ≤ x := ha.trans hx.1
      rw [relu, max_eq_right hx'])]
    rw [integral_pow]
    simp only [relu, max_eq_right ha, max_eq_right hb]
  · by_cases hb : b ≤ 0
    · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x hx => by
        rw [uIcc_of_le hab] at hx
        have hx' : x ≤ 0 := hx.2.trans hb
        simp [relu, max_eq_left hx', hn'])]
      simp [relu, max_eq_left hb, max_eq_left (le_of_not_ge ha)]
    · have ha' : a ≤ 0 := le_of_not_ge ha
      have hb' : 0 ≤ b := le_of_not_ge hb
      have hleft : (∫ x in a..0, relu x ^ n) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x hx => by
          rw [uIcc_of_le ha'] at hx
          simp [relu, max_eq_left hx.2, hn'])]
        simp
      have hright : (∫ x in 0..b, relu x ^ n) = b ^ (n + 1) / (n + 1 : ℝ) := by
        rw [intervalIntegral.integral_congr (g := fun x => x ^ n) (fun x hx => by
          rw [uIcc_of_le hb'] at hx
          simp [relu, max_eq_right hx.1])]
        rw [integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero n), sub_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable a 0) (hcont.intervalIntegrable 0 b), hleft, hright]
      simp [relu, max_eq_left ha', max_eq_right hb']

/-- A clipped power has the same endpoint antiderivative on both sides of zero. -/
theorem integral_relu_pow (n : ℕ) (hn : 0 < n) (a b : ℝ) :
    (∫ x in a..b, relu x ^ n) = (relu b ^ (n + 1) - relu a ^ (n + 1)) / (n + 1 : ℝ) := by
  rcases le_total a b with h | h
  · exact integral_relu_pow_of_le n hn h
  · rw [intervalIntegral.integral_symm (f := fun x => relu x ^ n) b a,
      integral_relu_pow_of_le n hn h, ← neg_div, neg_sub]

/-- The clipped power of an affine function on one uniform coordinate. -/
def intervalMoment (n : ℕ) (a b : ℝ) : ℝ :=
  (relu (a + b) ^ (n + 1) - relu b ^ (n + 1)) / (a * (n + 1))

theorem integral_relu_affine (n : ℕ) (hn : 0 < n) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (∫ x in (0 : ℝ)..1, relu (a * x + b) ^ n) = intervalMoment n a b := by
  rw [intervalIntegral.integral_comp_mul_add (f := fun x => relu x ^ n) ha,
    integral_relu_pow n hn, smul_eq_mul, intervalMoment]
  simp only [mul_one, mul_zero, zero_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem mul_relu_pow (n : ℕ) (hn : 0 < n) (x : ℝ) :
    x * relu x ^ n = relu x ^ (n + 1) := by
  rcases le_total 0 x with h | h
  · simp [relu, max_eq_right h, pow_succ, mul_comm]
  · simp [relu, max_eq_left h, zero_pow (Nat.ne_of_gt hn)]

/-- The mixed first-moment integral uses the same positive-part primitives. -/
def weightedIntervalMoment (n : ℕ) (a b : ℝ) : ℝ :=
  (intervalMoment (n + 1) a b - b * intervalMoment n a b) / a

theorem integral_weighted_relu_affine (n : ℕ) (hn : 0 < n) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (∫ x in (0 : ℝ)..1, x * relu (a * x + b) ^ n) = weightedIntervalMoment n a b := by
  have h₁ : Continuous (fun x : ℝ => relu (a * x + b) ^ n) := by fun_prop
  have h₂ : Continuous (fun x : ℝ => relu (a * x + b) ^ (n + 1)) := by fun_prop
  have hfun : ∀ x : ℝ, x * relu (a * x + b) ^ n =
      a⁻¹ * (relu (a * x + b) ^ (n + 1) - b * relu (a * x + b) ^ n) := by
    intro x
    rw [← mul_relu_pow n hn]
    field_simp
    ring
  rw [intervalIntegral.integral_congr (fun x _ => hfun x), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (h₂.intervalIntegrable _ _)
      ((continuous_const.mul h₁).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    integral_relu_affine (n + 1) (by omega) ha, integral_relu_affine n hn ha]
  unfold weightedIntervalMoment
  rw [inv_mul_eq_div]

private theorem integral_coordinate_law {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂AlignmentFrontier.coordinateLaw S) =
      S * f 0 + (1 - S) * (∫ x in 0..1, f x) := by
  have h0 : Integrable f (Measure.dirac (0 : ℝ)) := integrable_dirac (by finiteness)
  have hU : Integrable f (volume.restrict (Icc (0 : ℝ) 1)) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  rw [AlignmentFrontier.coordinateLaw, integral_add_measure
    (h0.smul_measure ENNReal.ofReal_ne_top) (hU.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc,
    ENNReal.toReal_ofReal hS, ENNReal.toReal_ofReal (sub_nonneg.mpr hS')]
  rfl

private theorem coordinate_ae_mem {S : ℝ} :
    ∀ᵐ x ∂AlignmentFrontier.coordinateLaw S, x ∈ Icc (0 : ℝ) 1 := by
  rw [AlignmentFrontier.coordinateLaw, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by simp) _,
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _⟩

private theorem feature_ae_mem {S : ℝ} :
    ∀ᵐ p ∂featureLaw S, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
  filter_upwards [coordinate_ae_mem] with x hx
  filter_upwards [coordinate_ae_mem] with y hy
  exact ⟨hx, hy⟩

private theorem feature_integrable {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Integrable f (featureLaw S) := by
  letI := featureLaw_probability hS hS'
  have h := hf.continuousOn.integrableOn_compact (μ := featureLaw S)
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem feature_ae_mem] at h

/-- Split the physical product law into its atom, its two uniform edges, and
its uniform square. Only the explicitly evaluated inner moment needs to be continuous. -/
theorem integral_sparse_product {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hi : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..1, f (x, y))) :
    (∫ p, f p ∂featureLaw S) =
      S ^ 2 * f (0, 0) +
      S * (1 - S) * ((∫ x in (0 : ℝ)..1, f (x, 0)) + (∫ y in (0 : ℝ)..1, f (0, y))) +
      (1 - S) ^ 2 * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (x, y)) := by
  have hInt := feature_integrable hS hS' hf
  have hx : Continuous (fun x : ℝ => f (x, 0)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have hinner : (fun x : ℝ => ∫ y, f (x, y) ∂AlignmentFrontier.coordinateLaw S) =
      fun x => S * f (x, 0) + (1 - S) * (∫ y in (0 : ℝ)..1, f (x, y)) := by
    funext x
    exact integral_coordinate_law hS hS' (hf.comp (continuous_const.prodMk continuous_id))
  rw [featureLaw, integral_prod _ hInt, hinner,
    integral_coordinate_law hS hS' (by fun_prop)]
  rw [intervalIntegral.integral_add
      ((continuous_const.mul hx).intervalIntegrable _ _)
      ((continuous_const.mul hi).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private theorem continuous_intervalMoment (n : ℕ) (a : ℝ) : Continuous (intervalMoment n a) := by
  unfold intervalMoment
  fun_prop

private theorem continuous_weightedIntervalMoment (n : ℕ) (a : ℝ) :
    Continuous (weightedIntervalMoment n a) := by
  unfold weightedIntervalMoment intervalMoment
  fun_prop

/-- Square contribution of the two-uniform component. -/
def squarePrediction (a g b : ℝ) : ℝ :=
  (intervalMoment 3 a (g + b) - intervalMoment 3 a b) / (g * 3)

/-- Target cross moment of the two-uniform component. -/
def squareCross (a g b : ℝ) : ℝ :=
  (weightedIntervalMoment 2 a (g + b) - weightedIntervalMoment 2 a b) / (g * 2)

private theorem interval_square_prediction {a g : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (∫ x in (0 : ℝ)..1, intervalMoment 2 g (a * x + b)) = squarePrediction a g b := by
  have he (x : ℝ) : intervalMoment 2 g (a * x + b) =
      (relu (a * x + (g + b)) ^ 3 - relu (a * x + b) ^ 3) / (g * 3) := by
    unfold intervalMoment
    rw [show g + (a * x + b) = a * x + (g + b) by ring]
    norm_num
  rw [intervalIntegral.integral_congr (fun x _ => he x), intervalIntegral.integral_div,
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_relu_affine 3 (by decide) ha, integral_relu_affine 3 (by decide) ha]
  rfl

private theorem interval_square_cross {a g : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (∫ x in (0 : ℝ)..1, x * intervalMoment 1 g (a * x + b)) = squareCross a g b := by
  have he (x : ℝ) : x * intervalMoment 1 g (a * x + b) =
      (x * relu (a * x + (g + b)) ^ 2 - x * relu (a * x + b) ^ 2) / (g * 2) := by
    unfold intervalMoment
    rw [show g + (a * x + b) = a * x + (g + b) by ring]
    norm_num
    ring
  rw [intervalIntegral.integral_congr (fun x _ => he x), intervalIntegral.integral_div,
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_weighted_relu_affine 2 (by decide) ha,
    integral_weighted_relu_affine 2 (by decide) ha]
  rfl

/-- Exact prediction moment for the physical sparse-uniform row. -/
theorem predictionMoment_eq {S a g : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    (ha : a ≠ 0) (hg : g ≠ 0) (b : ℝ) :
    predictionMoment S a g b =
      S ^ 2 * relu b ^ 2 +
        S * (1 - S) * (intervalMoment 2 a b + intervalMoment 2 g b) +
        (1 - S) ^ 2 * squarePrediction a g b := by
  have he (x : ℝ) : (∫ y in (0 : ℝ)..1, relu (a * x + g * y + b) ^ 2) =
      intervalMoment 2 g (a * x + b) := by
    rw [intervalIntegral.integral_congr (g := fun y => relu (g * y + (a * x + b)) ^ 2)
      (fun y _ => by rw [show a * x + g * y + b = g * y + (a * x + b) by ring]),
      integral_relu_affine 2 (by decide) hg]
  have hi : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..1, relu (a * x + g * y + b) ^ 2) := by
    simp only [he]
    exact (continuous_intervalMoment 2 g).comp (by fun_prop)
  unfold predictionMoment
  rw [integral_sparse_product hS hS' (by fun_prop) hi]
  simp only [mul_zero, zero_add, add_zero, he]
  rw [integral_relu_affine 2 (by decide) ha, interval_square_prediction ha, integral_relu_affine 2 (by decide) hg]

/-- Exact target cross moment for the physical sparse-uniform row. -/
theorem crossMoment_eq {S a g : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    (ha : a ≠ 0) (hg : g ≠ 0) (b : ℝ) :
    crossMoment S a g b =
      S * (1 - S) * weightedIntervalMoment 1 a b +
        (1 - S) ^ 2 * squareCross a g b := by
  have he (x : ℝ) : (∫ y in (0 : ℝ)..1, x * relu (a * x + g * y + b)) =
      x * intervalMoment 1 g (a * x + b) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_congr
      (g := fun y => relu (g * y + (a * x + b)) ^ (1 : ℕ))
      (fun y _ => by simp only [pow_one, show a * x + g * y + b = g * y + (a * x + b) by ring]),
      integral_relu_affine 1 (by decide) hg]
  have hi : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..1, x * relu (a * x + g * y + b)) := by
    simp only [he]
    exact continuous_id.mul ((continuous_intervalMoment 1 g).comp (by fun_prop))
  unfold crossMoment
  rw [integral_sparse_product hS hS' (by fun_prop) hi]
  simp only [zero_mul, mul_zero, add_zero, zero_add, intervalIntegral.integral_zero, he]
  rw [← integral_weighted_relu_affine 1 (by decide) ha, interval_square_cross ha]
  simp

/-- The polynomial numerator of the squared prediction moment, with positive
parts left intact so this one formula covers all clipping chambers. -/
def predictionNumerator (S a g b : ℝ) : ℝ :=
  12 * a * g * S ^ 2 * relu b ^ 2 +
    4 * S * (1 - S) *
      (g * (relu (a + b) ^ 3 - relu b ^ 3) + a * (relu (g + b) ^ 3 - relu b ^ 3)) +
    (1 - S) ^ 2 *
      (relu (a + (g + b)) ^ 4 - relu (a + b) ^ 4 - relu (g + b) ^ 4 + relu b ^ 4)

/-- The derivative in the own coefficient of the prediction numerator. -/
def predictionNumeratorDerivative (S a g b : ℝ) : ℝ :=
  12 * g * S ^ 2 * relu b ^ 2 +
    4 * S * (1 - S) *
      (3 * g * relu (a + b) ^ 2 + (relu (g + b) ^ 3 - relu b ^ 3)) +
    4 * (1 - S) ^ 2 * (relu (a + (g + b)) ^ 3 - relu (a + b) ^ 3)

/-- The squared prediction moment is exactly the first fraction in equation (4). -/
theorem predictionMoment_eq_numerator {S a g : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    (ha : a ≠ 0) (hg : g ≠ 0) (b : ℝ) :
    predictionMoment S a g b = predictionNumerator S a g b / (12 * a * g) := by
  rw [predictionMoment_eq hS hS' ha hg]
  unfold predictionNumerator squarePrediction intervalMoment
  norm_num
  field_simp
  ring

/-- The cross moment is exactly the second fraction in equation (4). -/
theorem crossMoment_eq_numerator {S a g : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    (ha : a ≠ 0) (hg : g ≠ 0) (b : ℝ) :
    crossMoment S a g b =
      (a * predictionNumeratorDerivative S a g b - predictionNumerator S a g b) /
        (24 * a ^ 2 * g) := by
  rw [crossMoment_eq hS hS' ha hg]
  unfold predictionNumeratorDerivative predictionNumerator squareCross weightedIntervalMoment
    intervalMoment
  norm_num
  field_simp
  simp only [← mul_relu_pow 3 (by decide), ← mul_relu_pow 2 (by decide)]
  ring

/-- A positive-part power of degree at least two has the expected derivative,
including at the kink, where both polynomial pieces have derivative zero. -/
theorem hasDerivAt_relu_pow_succ (n : ℕ) (hn : 0 < n) (x : ℝ) :
    HasDerivAt (fun z : ℝ => relu z ^ (n + 1)) ((n + 1 : ℝ) * relu x ^ n) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have hz : (n + 1 : ℝ) * relu x ^ n = 0 := by
      simp [relu, max_eq_left h.le, zero_pow (Nat.ne_of_gt hn)]
    rw [hz]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with z hz
    simp [relu, max_eq_left hz.le]
  · have hlim : Filter.Tendsto (fun z : ℝ => relu z ^ n) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc := (continuous_relu.pow n).continuousAt (x := (0 : ℝ))
      have hl : Filter.Tendsto (fun z : ℝ => relu z ^ n) (𝓝 (0 : ℝ)) (𝓝 (relu 0 ^ n)) := hc
      simpa [relu, zero_pow (Nat.ne_of_gt hn)] using hl.mono_left nhdsWithin_le_nhds
    rw [show (n + 1 : ℝ) * relu 0 ^ n = 0 by
      simp [relu, zero_pow (Nat.ne_of_gt hn)], hasDerivAt_iff_tendsto_slope]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0}ᶜ : Set ℝ))] with z hz
    have hz' : z ≠ 0 := hz
    rw [slope_def_field, show relu 0 ^ (n + 1) = 0 by simp [relu], sub_zero, sub_zero,
      ← mul_relu_pow n hn z, mul_div_cancel_left₀ _ hz']
  · have hpow : HasDerivAt (fun z : ℝ => z ^ (n + 1)) ((n + 1 : ℝ) * x ^ n) x := by
      simpa using hasDerivAt_pow (n + 1) x
    rw [relu, max_eq_right h.le]
    refine hpow.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with z hz
    simp [relu, max_eq_right hz.le]

/-- In equation (4), the stated derivative of the prediction numerator is the
actual derivative with respect to the own coefficient before substitution. -/
theorem hasDerivAt_predictionNumerator (S a g b : ℝ) :
    HasDerivAt (fun x => predictionNumerator S x g b)
      (predictionNumeratorDerivative S a g b) a := by
  have hA3 := (hasDerivAt_relu_pow_succ 2 (by decide) (a + b)).comp a
    ((hasDerivAt_id a).add_const b)
  have hA4 := (hasDerivAt_relu_pow_succ 3 (by decide) (a + b)).comp a
    ((hasDerivAt_id a).add_const b)
  have hD4 := (hasDerivAt_relu_pow_succ 3 (by decide) (a + (g + b))).comp a
    ((hasDerivAt_id a).add_const (g + b))
  unfold predictionNumerator predictionNumeratorDerivative
  convert ((((hasDerivAt_id a).const_mul (12 : ℝ)).mul_const g |>.mul_const (S ^ 2) |>.mul_const
      (relu b ^ 2)).add
    ((((hA3.sub_const (relu b ^ 3)).const_mul g).add
      ((hasDerivAt_id a).mul_const (relu (g + b) ^ 3 - relu b ^ 3))).const_mul
        (4 * S * (1 - S)))).add
    ((((hD4.sub hA4).sub_const (relu (g + b) ^ 4)).add_const (relu b ^ 4)).const_mul
      ((1 - S) ^ 2)) using 1
  norm_num [Function.comp_def]
  ring

/-- The positive-part pieces can be replaced by any sign-consistent clipping
choice, including either choice at an exact zero level. -/
theorem chamber_power_eq (n : ℕ) (hn : 0 < n) (active : Bool) (z : ℝ)
    (h : if active then 0 ≤ z else z ≤ 0) :
    (if active then z ^ n else 0) = relu z ^ n := by
  cases active
  · simp [relu, max_eq_left (show z ≤ 0 from h), zero_pow (Nat.ne_of_gt hn)]
  · simp [relu, max_eq_right (show 0 ≤ z from h)]

/-- The derivative of the clipped power is continuous across its switching point. -/
theorem contDiff_relu_pow_succ (n : ℕ) (hn : 0 < n) :
    ContDiff ℝ 1 (fun x : ℝ => relu x ^ (n + 1)) := by
  rw [contDiff_one_iff_deriv]
  constructor
  · exact fun x => (hasDerivAt_relu_pow_succ n hn x).differentiableAt
  · have hd : deriv (fun x : ℝ => relu x ^ (n + 1)) =
        fun x => (n + 1 : ℝ) * relu x ^ n := by
      funext x
      exact (hasDerivAt_relu_pow_succ n hn x).deriv
    rw [hd]
    fun_prop

/-- A chamber's polynomial piece has the same first derivative as the physical
clipped power at every point allowed by its closed sign guard. -/
theorem hasDerivAt_chamber_power (n : ℕ) (hn : 0 < n) (active : Bool) (z : ℝ)
    (h : if active then 0 ≤ z else z ≤ 0) :
    HasDerivAt (fun x : ℝ => if active then x ^ (n + 1) else 0)
      ((n + 1 : ℝ) * relu z ^ n) z := by
  cases active
  · have hz : z ≤ 0 := h
    simpa [relu, max_eq_left hz, zero_pow (Nat.ne_of_gt hn)] using
      hasDerivAt_const z (0 : ℝ)
  · have hz : 0 ≤ z := h
    simpa [relu, max_eq_right hz] using hasDerivAt_pow (n + 1) z

private theorem contDiff_relu_sq : ContDiff ℝ 1 (fun x : ℝ => relu x ^ 2) :=
  contDiff_relu_pow_succ 1 (by decide)

private theorem contDiff_relu_cube : ContDiff ℝ 1 (fun x : ℝ => relu x ^ 3) :=
  contDiff_relu_pow_succ 2 (by decide)

private theorem contDiff_relu_quartic : ContDiff ℝ 1 (fun x : ℝ => relu x ^ 4) :=
  contDiff_relu_pow_succ 3 (by decide)

section SmoothChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[local fun_prop] private theorem contDiff_relu_sq_comp {f : E → ℝ}
    (h : ContDiff ℝ 1 f) : ContDiff ℝ 1 (fun x => relu (f x) ^ 2) :=
  contDiff_relu_sq.comp h

@[local fun_prop] private theorem contDiff_relu_cube_comp {f : E → ℝ}
    (h : ContDiff ℝ 1 f) : ContDiff ℝ 1 (fun x => relu (f x) ^ 3) :=
  contDiff_relu_cube.comp h

@[local fun_prop] private theorem contDiff_relu_quartic_comp {f : E → ℝ}
    (h : ContDiff ℝ 1 f) : ContDiff ℝ 1 (fun x => relu (f x) ^ 4) :=
  contDiff_relu_quartic.comp h

/-- The physical prediction moment is C¹ in any smooth chart on which both
slopes stay nonzero, even when a clipping level is zero. -/
theorem contDiffOn_predictionMoment {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    {a g b : E → ℝ} (ha : ContDiff ℝ 1 a) (hg : ContDiff ℝ 1 g) (hb : ContDiff ℝ 1 b) :
    ContDiffOn ℝ 1 (fun x => predictionMoment S (a x) (g x) (b x))
      {x | a x ≠ 0 ∧ g x ≠ 0} := by
  refine (ContDiffOn.div (f := fun x => predictionNumerator S (a x) (g x) (b x))
    (g := fun x => 12 * a x * g x) ?_ ?_ ?_).congr ?_
  · apply ContDiff.contDiffOn
    unfold predictionNumerator
    fun_prop
  · exact (by fun_prop : ContDiff ℝ 1 (fun x => 12 * a x * g x)).contDiffOn
  · intro x hx
    exact mul_ne_zero (mul_ne_zero (by norm_num) hx.1) hx.2
  · intro x hx
    exact predictionMoment_eq_numerator hS hS' hx.1 hx.2 (b x)

/-- The physical target cross moment is also C¹ across every clipping level
in the nonzero-slope region. -/
theorem contDiffOn_crossMoment {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    {a g b : E → ℝ} (ha : ContDiff ℝ 1 a) (hg : ContDiff ℝ 1 g) (hb : ContDiff ℝ 1 b) :
    ContDiffOn ℝ 1 (fun x => crossMoment S (a x) (g x) (b x))
      {x | a x ≠ 0 ∧ g x ≠ 0} := by
  refine (ContDiffOn.div (f := fun x => a x * predictionNumeratorDerivative S (a x) (g x) (b x)
      - predictionNumerator S (a x) (g x) (b x))
    (g := fun x => 24 * (a x) ^ 2 * g x) ?_ ?_ ?_).congr ?_
  · apply ContDiff.contDiffOn
    unfold predictionNumeratorDerivative predictionNumerator
    fun_prop
  · exact (by fun_prop : ContDiff ℝ 1 (fun x => 24 * (a x) ^ 2 * g x)).contDiffOn
  · intro x hx
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx.1)) hx.2
  · intro x hx
    exact crossMoment_eq_numerator hS hS' hx.1 hx.2 (b x)

end SmoothChart

/-- The three normalized variables are respectively the weight ratio and
the two rescaled biases. -/
abbrev MixedChart := ℝ × ℝ × ℝ

def mixedCross (S I : ℝ) (x : MixedChart) : ℝ :=
  crossMoment S 1 (-x.1) x.2.1 + I * x.1 * crossMoment S x.1 (-1) x.2.2

def mixedPrediction (S I : ℝ) (x : MixedChart) : ℝ :=
  predictionMoment S 1 (-x.1) x.2.1 + I * x.1 ^ 2 * predictionMoment S x.1 (-1) x.2.2

def mixedInterference (x : MixedChart) : ℝ := 2 * x.1 ^ 2

def mixedGain (S I penalty : ℝ) (x : MixedChart) : ℝ :=
  mixedCross S I x ^ 2 / (mixedPrediction S I x + penalty * mixedInterference x)

def paperP (S I : ℝ) (x : MixedChart) : ℝ :=
  -(predictionNumeratorDerivative S 1 (-x.1) x.2.1 -
    predictionNumerator S 1 (-x.1) x.2.1 +
    I * (x.1 * predictionNumeratorDerivative S x.1 (-1) x.2.2 -
      predictionNumerator S x.1 (-1) x.2.2))

def paperQ (S I : ℝ) (x : MixedChart) : ℝ :=
  -2 * (predictionNumerator S 1 (-x.1) x.2.1 +
    I * x.1 ^ 2 * predictionNumerator S x.1 (-1) x.2.2)

/-- Both scalings in equation (5) use the actual physical row moments. -/
theorem paperPQ_eq {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    (I : ℝ) (x : MixedChart) (hx : 0 < x.1) :
    paperP S I x = 24 * x.1 * mixedCross S I x ∧
      paperQ S I x = 24 * x.1 * mixedPrediction S I x := by
  rcases x with ⟨t, h, k⟩
  change 0 < t at hx
  constructor
  · unfold paperP mixedCross
    dsimp only
    rw [crossMoment_eq_numerator hS hS' one_ne_zero (neg_ne_zero.mpr hx.ne'),
      crossMoment_eq_numerator hS hS' hx.ne' (by norm_num : (-1 : ℝ) ≠ 0)]
    norm_num
    field_simp [hx.ne']
    ring
  · unfold paperQ mixedPrediction
    dsimp only
    rw [predictionMoment_eq_numerator hS hS' one_ne_zero (neg_ne_zero.mpr hx.ne'),
      predictionMoment_eq_numerator hS hS' hx.ne' (by norm_num : (-1 : ℝ) ≠ 0)]
    norm_num
    field_simp [hx.ne']
    ring

private theorem predictionMoment_nonneg (S a g b : ℝ) : 0 ≤ predictionMoment S a g b :=
  integral_nonneg (fun _ => sq_nonneg _)

/-- On the mixed chart the profiled denominator is strictly positive at
positive penalty because the prediction moment is nonnegative. -/
theorem mixed_denominator_pos {S I penalty : ℝ} (hI : 0 ≤ I) (hp : 0 < penalty)
    {x : MixedChart} (hx : 0 < x.1) :
    0 < mixedPrediction S I x + penalty * mixedInterference x := by
  have hd : 0 ≤ mixedPrediction S I x := by
    unfold mixedPrediction
    exact add_nonneg (predictionMoment_nonneg _ _ _ _)
      (mul_nonneg (mul_nonneg hI (sq_nonneg _)) (predictionMoment_nonneg _ _ _ _))
  have hr : 0 < mixedInterference x := by unfold mixedInterference; positivity
  exact add_pos_of_nonneg_of_pos hd (mul_pos hp hr)

theorem mixedCross_contDiffOn {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (I : ℝ) :
    ContDiffOn ℝ 1 (mixedCross S I) {x : MixedChart | 0 < x.1} := by
  have h₁ := (contDiffOn_crossMoment hS hS' (a := fun _ : MixedChart => 1)
    (g := fun x => -x.1) (b := fun x => x.2.1) (by fun_prop) (by fun_prop) (by fun_prop)).mono
      (t := {x : MixedChart | 0 < x.1}) (fun x hx => ⟨one_ne_zero, neg_ne_zero.mpr (ne_of_gt hx)⟩)
  have h₂ := (contDiffOn_crossMoment hS hS' (a := fun x : MixedChart => x.1)
    (g := fun _ => -1) (b := fun x => x.2.2) (by fun_prop) (by fun_prop) (by fun_prop)).mono
      (t := {x : MixedChart | 0 < x.1}) (fun x hx => ⟨ne_of_gt hx, by norm_num⟩)
  exact h₁.add ((by fun_prop : ContDiff ℝ 1 (fun x : MixedChart => I * x.1)).contDiffOn.mul h₂)

theorem mixedPrediction_contDiffOn {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (I : ℝ) :
    ContDiffOn ℝ 1 (mixedPrediction S I) {x : MixedChart | 0 < x.1} := by
  have h₁ := (contDiffOn_predictionMoment hS hS' (a := fun _ : MixedChart => 1)
    (g := fun x => -x.1) (b := fun x => x.2.1) (by fun_prop) (by fun_prop) (by fun_prop)).mono
      (t := {x : MixedChart | 0 < x.1}) (fun x hx => ⟨one_ne_zero, neg_ne_zero.mpr (ne_of_gt hx)⟩)
  have h₂ := (contDiffOn_predictionMoment hS hS' (a := fun x : MixedChart => x.1)
    (g := fun _ => -1) (b := fun x => x.2.2) (by fun_prop) (by fun_prop) (by fun_prop)).mono
      (t := {x : MixedChart | 0 < x.1}) (fun x hx => ⟨ne_of_gt hx, by norm_num⟩)
  exact h₁.add
    ((by fun_prop : ContDiff ℝ 1 (fun x : MixedChart => I * x.1 ^ 2)).contDiffOn.mul h₂)

/-- Clipping ties are interior to the smooth physical chart for mixed gain. -/
theorem mixedGain_contDiffOn {S I penalty : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    (hI : 0 ≤ I) (hp : 0 < penalty) :
    ContDiffOn ℝ 1 (mixedGain S I penalty) {x : MixedChart | 0 < x.1} := by
  apply (mixedCross_contDiffOn hS hS' I).pow 2 |>.div
  · apply (mixedPrediction_contDiffOn hS hS' I).add
    apply ContDiff.contDiffOn
    unfold mixedInterference
    fun_prop
  · intro x hx
    exact (mixed_denominator_pos hI hp hx).ne'

private theorem relu_mul_scale {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    relu (t * z) = t * relu z := by
  unfold relu
  rcases le_total 0 z with hz | hz
  · simp [max_eq_right hz, max_eq_right (mul_nonneg ht hz)]
  · simp [max_eq_left hz, max_eq_left (mul_nonpos_of_nonneg_of_nonpos ht hz)]

private theorem crossMoment_scale {t : ℝ} (ht : 0 ≤ t) (S a g b : ℝ) :
    crossMoment S (t * a) (t * g) (t * b) = t * crossMoment S a g b := by
  unfold crossMoment
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    dsimp only
    rw [show t * a * p.1 + t * g * p.2 + t * b =
      t * (a * p.1 + g * p.2 + b) by ring, relu_mul_scale ht]
    ring

private theorem predictionMoment_scale {t : ℝ} (ht : 0 ≤ t) (S a g b : ℝ) :
    predictionMoment S (t * a) (t * g) (t * b) = t ^ 2 * predictionMoment S a g b := by
  unfold predictionMoment
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    dsimp only
    rw [show t * a * p.1 + t * g * p.2 + t * b =
      t * (a * p.1 + g * p.2 + b) by ring, relu_mul_scale ht, mul_pow]

/-- The candidate chart uses the same physical objective and normalization as
the original problem, including both freely varying biases. -/
theorem objective_opposite_chart {S s : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (hs : 0 ≤ s)
    (I penalty : ℝ) (x : MixedChart) (hx : 0 ≤ x.1) :
    objective S I penalty (Real.sqrt s) (-x.1 * Real.sqrt s) (s * x.2.1) (s * x.1 * x.2.2) =
      rayEnergy ((1 + I) * ((1 - S) / 3)) (mixedCross S I x) (mixedPrediction S I x)
        (mixedInterference x) penalty s := by
  rw [objective_opposite_ray hS hS' hs, targetMoment_eq hS hS']
  unfold mixedCross mixedPrediction mixedInterference
  rw [pow_two x.1, show -x.1 = x.1 * (-1) by ring,
    ← pow_two x.1]
  have he : crossMoment S (x.1 ^ 2) (x.1 * (-1)) (x.1 * x.2.2) =
      x.1 * crossMoment S x.1 (-1) x.2.2 := by
    rw [pow_two, crossMoment_scale hx]
  have hd : predictionMoment S (x.1 ^ 2) (x.1 * (-1)) (x.1 * x.2.2) =
      x.1 ^ 2 * predictionMoment S x.1 (-1) x.2.2 := by
    rw [pow_two x.1]
    simpa only [pow_two] using predictionMoment_scale hx S x.1 (-1) x.2.2
  rw [he, hd]
  simp only [mul_neg, mul_one, mul_assoc]

/-- A global minimizer with opposite weights produces a ray minimizer in
the physical chart. No boundedness or chamber assumption is required. -/
theorem opposite_globalMinimizer_has_minimizing_ray {S I penalty w₁ w₂ b₁ b₂ : ℝ}
    (hS : 0 ≤ S) (hS' : S ≤ 1) (hcross : w₁ * w₂ < 0)
    (hmin : GloballyMinimizes S I penalty w₁ w₂ b₁ b₂) :
    ∃ s > 0, ∃ x : MixedChart, 0 < x.1 ∧
      objective S I penalty w₁ w₂ b₁ b₂ =
        rayEnergy ((1 + I) * ((1 - S) / 3)) (mixedCross S I x) (mixedPrediction S I x)
          (mixedInterference x) penalty s ∧
      ∀ y : MixedChart, 0 < y.1 → ∀ u : ℝ, 0 ≤ u →
        rayEnergy ((1 + I) * ((1 - S) / 3)) (mixedCross S I x) (mixedPrediction S I x)
          (mixedInterference x) penalty s ≤
        rayEnergy ((1 + I) * ((1 - S) / 3)) (mixedCross S I y) (mixedPrediction S I y)
          (mixedInterference y) penalty u := by
  obtain ⟨s, hs, t, ht, h, k, hr⟩ := opposite_objective_has_chart hcross
  let x : MixedChart := (t, h, k)
  have hx : 0 < x.1 := ht
  have he := hr.trans (objective_opposite_chart hS hS' hs.le I penalty x hx.le)
  refine ⟨s, hs, x, hx, he, ?_⟩
  intro y hy u hu
  rw [← he, ← objective_opposite_chart hS hS' hu I penalty y hy.le]
  exact hmin _ _ _ _


private theorem crossMoment_nonneg (S a g b : ℝ) : 0 ≤ crossMoment S a g b := by
  unfold crossMoment
  apply integral_nonneg_of_ae
  filter_upwards [feature_ae_mem (S := S)] with p hp
  exact mul_nonneg hp.1.1 (le_max_left _ _)

theorem mixedCross_nonneg {S I : ℝ} (hI : 0 ≤ I) {x : MixedChart} (hx : 0 ≤ x.1) :
    0 ≤ mixedCross S I x := by
  unfold mixedCross
  exact add_nonneg (crossMoment_nonneg _ _ _ _)
    (mul_nonneg (mul_nonneg hI hx) (crossMoment_nonneg _ _ _ _))


/-- A positive-scale ray which minimizes over the physical chart maximizes
the profiled mixed gain on that chart. -/
theorem maximizing_mixedGain_of_ray_min {S I penalty C s : ℝ} {x : MixedChart}
    (hI : 0 ≤ I) (hp : 0 < penalty) (hx : 0 < x.1)
    (hr : ∀ y : MixedChart, 0 < y.1 → ∀ u : ℝ, 0 ≤ u →
        rayEnergy C (mixedCross S I x) (mixedPrediction S I x) (mixedInterference x) penalty s ≤
        rayEnergy C (mixedCross S I y) (mixedPrediction S I y) (mixedInterference y) penalty u) :
    IsMaxOn (mixedGain S I penalty) {y | 0 < y.1} x := by
  have hxden := mixed_denominator_pos (S := S) hI hp hx
  have hxenergy : C - mixedGain S I penalty x ≤
      rayEnergy C (mixedCross S I x) (mixedPrediction S I x) (mixedInterference x) penalty s := by
    unfold mixedGain
    rw [rayEnergy_completeSquare _ _ _ _ _ _ hxden.ne']
    exact le_add_of_nonneg_right (mul_nonneg hxden.le (sq_nonneg _))
  intro y hy
  have hyden := mixed_denominator_pos (S := S) hI hp hy
  let u := mixedCross S I y / (mixedPrediction S I y + penalty * mixedInterference y)
  have hu : 0 ≤ u := div_nonneg (mixedCross_nonneg hI hy.le) hyden.le
  have hyenergy : rayEnergy C (mixedCross S I y) (mixedPrediction S I y)
      (mixedInterference y) penalty u = C - mixedGain S I penalty y := by
    rw [rayEnergy_completeSquare _ _ _ _ _ _ hyden.ne']
    simp [u, mixedGain]
  have hcomp := hxenergy.trans ((hr y hy u hu).trans_eq hyenergy)
  change mixedGain S I penalty y ≤ mixedGain S I penalty x
  linarith only [hcomp]

/-- An actual opposite-sign global minimizer provides a maximizing point of
the profiled mixed gain, even when some competing rays have zero cross moment. -/
theorem opposite_globalMinimizer_maximizes_mixedGain {S I penalty w₁ w₂ b₁ b₂ : ℝ}
    (hS : 0 ≤ S) (hS' : S ≤ 1) (hI : 0 ≤ I) (hp : 0 < penalty)
    (hcross : w₁ * w₂ < 0) (hmin : GloballyMinimizes S I penalty w₁ w₂ b₁ b₂) :
    ∃ x : MixedChart, 0 < x.1 ∧ IsMaxOn (mixedGain S I penalty) {y | 0 < y.1} x := by
  obtain ⟨s, hs, x, hx, he, hr⟩ := opposite_globalMinimizer_has_minimizing_ray hS hS' hcross hmin
  exact ⟨x, hx, maximizing_mixedGain_of_ray_min hI hp hx hr⟩

/-- An opposite-sign global minimizer yields full ambient stationarity of
the physical mixed gain, including on a zero clipping level. -/
theorem opposite_globalMinimizer_stationary {S I penalty w₁ w₂ b₁ b₂ : ℝ}
    (hS : 0 ≤ S) (hS' : S ≤ 1) (hI : 0 ≤ I) (hp : 0 < penalty)
    (hcross : w₁ * w₂ < 0) (hmin : GloballyMinimizes S I penalty w₁ w₂ b₁ b₂) :
    ∃ x : MixedChart, 0 < x.1 ∧
      IsMaxOn (mixedGain S I penalty) {y | 0 < y.1} x ∧
      HasFDerivAt (mixedGain S I penalty) (0 : MixedChart →L[ℝ] ℝ) x := by
  obtain ⟨x, hx, hm⟩ :=
    opposite_globalMinimizer_maximizes_mixedGain hS hS' hI hp hcross hmin
  have hopen : IsOpen {y : MixedChart | 0 < y.1} :=
    isOpen_lt continuous_const continuous_fst
  have hnhds : {y : MixedChart | 0 < y.1} ∈ 𝓝 x := hopen.mem_nhds hx
  have hlocal : IsLocalMax (mixedGain S I penalty) x := Filter.mem_of_superset hnhds hm
  have hdiff := ((mixedGain_contDiffOn hS hS' hI hp).differentiableOn_one x hx).differentiableAt hnhds
  refine ⟨x, hx, hm, ?_⟩
  simpa only [hlocal.fderiv_eq_zero] using hdiff.hasFDerivAt


end

#print axioms MAIS.O51Moments.integral_sparse_product
#print axioms MAIS.O51Moments.predictionMoment_eq_numerator
#print axioms MAIS.O51Moments.crossMoment_eq_numerator
#print axioms MAIS.O51Moments.hasDerivAt_predictionNumerator
#print axioms MAIS.O51Moments.hasDerivAt_chamber_power
#print axioms MAIS.O51Moments.paperPQ_eq
#print axioms MAIS.O51Moments.mixedGain_contDiffOn
#print axioms MAIS.O51Moments.opposite_globalMinimizer_has_minimizing_ray
#print axioms MAIS.O51Moments.opposite_globalMinimizer_maximizes_mixedGain
#print axioms MAIS.O51Moments.opposite_globalMinimizer_stationary

end MAIS.O51Moments
