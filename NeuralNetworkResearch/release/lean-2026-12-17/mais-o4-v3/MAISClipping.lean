import MAISReLU
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Two-feature clipping estimates for MAIS O48 and O49

The loss below expands the independent sparse-uniform input law into its
atom, two singleton components, and square-uniform component.
-/

open MeasureTheory Set
open scoped Interval

namespace MAIS

noncomputable section

def variance (s : ℝ) : ℝ := (1 - s) * (1 + 3 * s) / 12

def pairExpectation (s : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  s ^ 2 * f 0 0 +
    s * (1 - s) * ((∫ x in 0..1, f x 0) + ∫ y in 0..1, f 0 y) +
    (1 - s) ^ 2 * (∫ x in 0..1, ∫ y in 0..1, f x y)

def affineLoss (q x y : ℝ) : ℝ :=
  (x - (q + (x - y)) / 2) ^ 2 + (y - (q + (y - x)) / 2) ^ 2

def clippedLoss (q x y : ℝ) : ℝ :=
  (x - relu ((q + (x - y)) / 2)) ^ 2 + (y - relu ((q + (y - x)) / 2)) ^ 2

def scaledLoss (t x y : ℝ) : ℝ :=
  (x - relu (t * (x - y))) ^ 2 + (y - relu (t * (y - x))) ^ 2

/-- The gain from clipping an affine score to zero. -/
theorem clipping_gain_identity (x z : ℝ) :
    (x - z) ^ 2 - (x - relu z) ^ 2 = relu (-z) ^ 2 + 2 * x * relu (-z) := by
  rcases le_total z 0 with hz | hz
  · rw [relu, max_eq_left hz, relu, max_eq_right (neg_nonneg.mpr hz)]
    ring
  · rw [relu, max_eq_right hz, relu, max_eq_left (neg_nonpos.mpr hz)]
    ring

/-- The clipping gain is convex in the score for a nonnegative target. -/
theorem clipping_gain_convex {x : ℝ} (hx : 0 ≤ x) :
    ConvexOn ℝ univ (fun z : ℝ => relu (-z) ^ 2 + 2 * x * relu (-z)) := by
  refine ⟨convex_univ, ?_⟩
  intro z _ w _ a b ha hb hab
  let u := relu (-z)
  let v := relu (-w)
  let r := relu (-(a * z + b * w))
  change r ^ 2 + 2 * x * r ≤ a * (u ^ 2 + 2 * x * u) + b * (v ^ 2 + 2 * x * v)
  have hu : 0 ≤ u := le_max_left _ _
  have hv : 0 ≤ v := le_max_left _ _
  have hr : 0 ≤ r := le_max_left _ _
  have hzu : -z ≤ u := le_max_right _ _
  have hwv : -w ≤ v := le_max_right _ _
  have hrs : r ≤ a * u + b * v := by
    apply max_le (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv))
    linarith only [mul_le_mul_of_nonneg_left hzu ha, mul_le_mul_of_nonneg_left hwv hb]
  have hg : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    linear_combination -(a * u ^ 2 + b * v ^ 2) * hab
  calc
    _ ≤ (a * u + b * v) ^ 2 + 2 * x * (a * u + b * v) :=
      add_le_add (pow_le_pow_left₀ hr hrs _) (mul_le_mul_of_nonneg_left hrs (by positivity))
    _ ≤ _ := by nlinarith only [hg, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]

/-- A mean-preserving random score raises clipped risk by at most its affine-risk increase. -/
theorem integral_clipped_loss_le_of_affine_control {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {score : Ω → ℝ} {x z V : ℝ}
    (hx : 0 ≤ x) (hscore : Integrable score μ) (hmean : (∫ y, score y ∂μ) = z)
    (haff : Integrable (fun y => (x - score y) ^ 2) μ)
    (hgain : Integrable (fun y => relu (-score y) ^ 2 + 2 * x * relu (-score y)) μ)
    (hbound : (∫ y, (x - score y) ^ 2 ∂μ) ≤ (x - z) ^ 2 + V) :
    (∫ y, (x - relu (score y)) ^ 2 ∂μ) ≤ (x - relu z) ^ 2 + V := by
  have hcontinuous : Continuous (fun s : ℝ => relu (-s) ^ 2 + 2 * x * relu (-s)) := by
    unfold relu
    fun_prop
  have hJensen := (clipping_gain_convex hx).map_integral_le hcontinuous.continuousOn
    isClosed_univ (by simp) hscore hgain
  rw [hmean] at hJensen
  have heq (y : Ω) : (x - relu (score y)) ^ 2 =
      (x - score y) ^ 2 - (relu (-score y) ^ 2 + 2 * x * relu (-score y)) := by
    linarith only [clipping_gain_identity x (score y)]
  simp_rw [heq]
  rw [integral_sub haff hgain]
  linarith only [hJensen, hbound, clipping_gain_identity x z]

private theorem relu_sq_error_le {x p : ℝ} (hx : 0 ≤ x) :
    (x - relu p) ^ 2 ≤ (x - p) ^ 2 := by
  rcases le_or_gt 0 p with hp | hp
  · simp [relu, max_eq_right hp]
  · rw [relu, max_eq_left hp.le, sub_zero]
    nlinarith [mul_nonneg hx (neg_nonneg.mpr hp.le), sq_nonneg p]

private theorem clippedLoss_le (q x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    clippedLoss q x y ≤ affineLoss q x y :=
  add_le_add (relu_sq_error_le hx) (relu_sq_error_le hy)

private theorem clippedLoss_axis (q y : ℝ) (hq : 0 ≤ q) (hy : q ≤ y) :
    clippedLoss q 0 y = affineLoss q 0 y - (y - q) ^ 2 / 4 := by
  have h₁ : (q + (0 - y)) / 2 ≤ 0 := by linarith
  have h₂ : 0 ≤ (q + (y - 0)) / 2 := by linarith
  simp only [clippedLoss, affineLoss, relu, max_eq_left h₁, max_eq_right h₂]
  ring

private theorem clippedLoss_swap (q x y : ℝ) : clippedLoss q x y = clippedLoss q y x := by
  unfold clippedLoss
  rw [add_comm]

private theorem affineLoss_swap (q x y : ℝ) : affineLoss q x y = affineLoss q y x := by
  unfold affineLoss
  rw [add_comm]

private theorem continuous_inner {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ y in (0 : ℝ)..1, f x y) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous (μ := volume) hf isCompact_Icc

private theorem integral_congr_of_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, f x = g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x :=
  intervalIntegral.integral_congr (by simpa only [uIcc_of_le hab] using h)

private theorem integral_quadratic (a b A B C : ℝ) :
    (∫ x in a..b, A * x ^ 2 + B * x + C) =
      A * ((b ^ 3 - a ^ 3) / 3) + B * ((b ^ 2 - a ^ 2) / 2) + C * (b - a) := by
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- Own-coordinate error on the uniform component when the preactivation
crosses zero at `r` and interference is absent. -/
theorem ownUniformLoss_of_threshold {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∫ x in 0..1, (x - relu (a * (x - r))) ^ 2) =
      (a - 1) ^ 2 / 3 - a * (a - 1) * r + a ^ 2 * r ^ 2 - a * (a + 1) * r ^ 3 / 3 := by
  let f := fun x : ℝ => (x - relu (a * (x - r))) ^ 2
  have hf : Continuous f := by dsimp [f, relu]; fun_prop
  change (∫ x in (0 : ℝ)..1, f x) = _
  have hlo : (∫ x in (0 : ℝ)..r, f x) = r ^ 3 / 3 := by
    calc
      _ = ∫ x in (0 : ℝ)..r, x ^ 2 := integral_congr_of_le hr (fun x hx => by
        simp [f, relu, max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hx.2))])
      _ = _ := by rw [integral_pow]; ring
  have hhi : (∫ x in r..(1 : ℝ), f x) =
      (a - 1) ^ 2 * ((1 - r ^ 3) / 3) + (-2 * a * (a - 1) * r) * ((1 - r ^ 2) / 2) +
        (a * r) ^ 2 * (1 - r) := by
    calc
      _ = ∫ x in r..(1 : ℝ), (a - 1) ^ 2 * x ^ 2 + (-2 * a * (a - 1) * r) * x +
          (a * r) ^ 2 := integral_congr_of_le hr' (fun x hx => by
        dsimp only [f]
        rw [relu, max_eq_right (mul_nonneg ha (sub_nonneg.mpr hx.1))]
        ring)
      _ = _ := by rw [integral_quadratic]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 r) (hf.intervalIntegrable (μ := volume) r 1), hlo, hhi]
  ring

/-- Factorized excess own-input loss above the optimal threshold `(a-1)/(a+1)`. -/
theorem ownUniformLoss_threshold_gap {a r : ℝ} (ha : 1 ≤ a) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∫ x in 0..1, (x - relu (a * (x - r))) ^ 2) - (a - 1) ^ 2 / (3 * (a + 1) ^ 2) =
      (a / 3) * (a + 2 - (a + 1) * r) * (r - (a - 1) / (a + 1)) ^ 2 := by
  rw [ownUniformLoss_of_threshold (by linarith) hr hr']
  have hd : a + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Expected error of predicting a sparse-uniform coordinate by its mean. -/
theorem mean_prediction_loss (s : ℝ) :
    s * ((1 - s) / 2) ^ 2 + (1 - s) * (∫ x in 0..1, (x - (1 - s) / 2) ^ 2) =
      variance s := by
  have h : (∫ x in 0..1, (x - (1 - s) / 2) ^ 2) =
      ∫ x in 0..1, 1 * x ^ 2 + (s - 1) * x + ((1 - s) / 2) ^ 2 := by
    congr 1
    funext x
    ring
  rw [h, integral_quadratic]
  unfold variance
  ring

private theorem integral_shift_square (a b c : ℝ) :
    (∫ x in a..b, (x - c) ^ 2 / 4) = ((b - c) ^ 3 - (a - c) ^ 3) / 12 := by
  calc
    _ = ∫ x in a..b, (1 / 4) * x ^ 2 + (-c / 2) * x + c ^ 2 / 4 := by
      congr 1
      funext x
      ring
    _ = _ := by rw [integral_quadratic]; ring

private theorem clipping_axis_integral (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (∫ y in 0..1, clippedLoss q 0 y) ≤
      (∫ y in 0..1, affineLoss q 0 y) - (1 - q) ^ 3 / 12 := by
  have hc : Continuous (clippedLoss q 0) := by unfold clippedLoss relu; fun_prop
  have ha : Continuous (affineLoss q 0) := by unfold affineLoss; fun_prop
  have hs : Continuous (fun y : ℝ => (y - q) ^ 2 / 4) := by fun_prop
  have hlow := intervalIntegral.integral_mono_on (μ := volume) hq
    (hc.intervalIntegrable (μ := volume) _ _) (ha.intervalIntegrable (μ := volume) _ _)
    (fun y hy => clippedLoss_le q 0 y le_rfl hy.1)
  have hhigh : (∫ y in q..1, clippedLoss q 0 y) =
      (∫ y in q..1, affineLoss q 0 y) - (1 - q) ^ 3 / 12 := by
    calc
      _ = ∫ y in q..1, (affineLoss q 0 y - (y - q) ^ 2 / 4) :=
        integral_congr_of_le hq' (fun y hy => clippedLoss_axis q y hq hy.1)
      _ = _ := by
        rw [intervalIntegral.integral_sub (ha.intervalIntegrable (μ := volume) _ _) (hs.intervalIntegrable (μ := volume) _ _),
          integral_shift_square]
        ring
  linarith [intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 q) (hc.intervalIntegrable (μ := volume) q 1),
    intervalIntegral.integral_add_adjacent_intervals
      (ha.intervalIntegrable (μ := volume) 0 q) (ha.intervalIntegrable (μ := volume) q 1)]

private theorem affine_segment (q x : ℝ) :
    (∫ y in 0..1, affineLoss q x y) = 1 / 6 + (x - q) / 2 + (x - q) ^ 2 / 2 := by
  calc
    _ = ∫ y in 0..1, (1 / 2) * y ^ 2 + (x - q) * y + (x - q) ^ 2 / 2 := by
      congr 1
      funext y
      unfold affineLoss
      ring
    _ = _ := by rw [integral_quadratic]; ring

private theorem affine_expectation (s : ℝ) :
    pairExpectation s (affineLoss (1 - s)) = variance s := by
  let q := 1 - s
  change pairExpectation s (affineLoss q) = variance s
  have hswap : (∫ x in 0..1, affineLoss q x 0) = ∫ x in 0..1, affineLoss q 0 x := by
    congr 1
    funext x
    exact affineLoss_swap q x 0
  have hdouble : (∫ x in 0..1, ∫ y in 0..1, affineLoss q x y) =
      1 / 12 + s ^ 2 / 2 := by
    simp_rw [affine_segment]
    calc
      _ = ∫ x in 0..1, (1 / 2) * x ^ 2 + (1 / 2 - q) * x + (1 / 6 - q / 2 + q ^ 2 / 2) := by
        congr 1
        funext x
        ring
      _ = _ := by rw [integral_quadratic]; dsimp [q]; ring
  rw [pairExpectation, hswap, affine_segment, hdouble]
  unfold affineLoss variance
  dsimp [q]
  ring

/-- The actual mixed-law loss of the clipped opposite projection saves at least
`(1 - s) * s^4 / 6` over the affine error. -/
theorem clipped_pair_bound (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    pairExpectation s (clippedLoss (1 - s)) ≤ variance s - (1 - s) * s ^ 4 / 6 := by
  let q := 1 - s
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hq' : q ≤ 1 := by dsimp [q]; linarith
  have hc : Continuous (Function.uncurry (clippedLoss q)) := by
    unfold Function.uncurry clippedLoss relu
    fun_prop
  have ha : Continuous (Function.uncurry (affineLoss q)) := by
    unfold Function.uncurry affineLoss
    fun_prop
  have hdouble : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, clippedLoss q x y) ≤
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, affineLoss q x y := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_inner hc).intervalIntegrable (μ := volume) _ _)
      ((continuous_inner ha).intervalIntegrable (μ := volume) _ _) ?_
    intro x hx
    have hcx : Continuous (clippedLoss q x) := by unfold clippedLoss relu; fun_prop
    have hax : Continuous (affineLoss q x) := by unfold affineLoss; fun_prop
    exact intervalIntegral.integral_mono_on zero_le_one
      (hcx.intervalIntegrable (μ := volume) _ _) (hax.intervalIntegrable (μ := volume) _ _)
      (fun y hy => clippedLoss_le q x y hx.1 hy.1)
  have hswapC : (∫ x in 0..1, clippedLoss q x 0) = ∫ x in 0..1, clippedLoss q 0 x := by
    congr 1
    funext x
    exact clippedLoss_swap q x 0
  have hswapA : (∫ x in 0..1, affineLoss q x 0) = ∫ x in 0..1, affineLoss q 0 x := by
    congr 1
    funext x
    exact affineLoss_swap q x 0
  have haxis := clipping_axis_integral q hq hq'
  have hatom := mul_le_mul_of_nonneg_left (clippedLoss_le q 0 0 le_rfl le_rfl) (sq_nonneg s)
  have hweightedAxis := mul_le_mul_of_nonneg_left (add_le_add haxis haxis) (mul_nonneg hs hq)
  have hweightedDouble := mul_le_mul_of_nonneg_left hdouble (sq_nonneg q)
  have h := add_le_add (add_le_add hatom hweightedAxis) hweightedDouble
  change pairExpectation s (clippedLoss q) ≤ variance s - q * s ^ 4 / 6
  rw [← affine_expectation s]
  change pairExpectation s (clippedLoss q) ≤ pairExpectation s (affineLoss q) - _
  unfold pairExpectation
  rw [hswapC, hswapA]
  convert h using 1; dsimp [q]; ring

theorem clipped_pair_strict (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    pairExpectation s (clippedLoss (1 - s)) < variance s := by
  have hq : 0 < 1 - s := sub_pos.mpr hs'
  exact (clipped_pair_bound s hs.le hs'.le).trans_lt (sub_lt_self _ (by positivity))


private theorem scaledLoss_of_le (t x y : ℝ) (ht : 0 ≤ t) (hy : y ≤ x) :
    scaledLoss t x y = (x - t * (x - y)) ^ 2 + y ^ 2 := by
  have h₁ := mul_nonneg ht (sub_nonneg.mpr hy)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hy)
  simp [scaledLoss, relu, max_eq_right h₁, max_eq_left h₂]

private theorem scaledLoss_of_ge (t x y : ℝ) (ht : 0 ≤ t) (hy : x ≤ y) :
    scaledLoss t x y = x ^ 2 + (y - t * (y - x)) ^ 2 := by
  have h₁ := mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hy)
  have h₂ := mul_nonneg ht (sub_nonneg.mpr hy)
  simp [scaledLoss, relu, max_eq_right h₂, max_eq_left h₁]

private theorem scaled_axis (t : ℝ) (ht : 0 ≤ t) :
    (∫ x in 0..1, scaledLoss t x 0) = (1 - t) ^ 2 / 3 := by
  calc
    _ = ∫ x in 0..1, (1 - t) ^ 2 * x ^ 2 :=
      integral_congr_of_le zero_le_one (by
        intro x hx
        rw [scaledLoss_of_le _ _ _ ht hx.1]
        ring)
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_pow]; ring

private theorem scaled_inner (t x : ℝ) (ht : 0 ≤ t) (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ y in 0..1, scaledLoss t x y) =
      (2 / 3) * ((1 - t) ^ 2 - (1 + t ^ 2)) * x ^ 3 +
        ((1 + t ^ 2) * x ^ 2 + (1 - t) * t * x + (1 - t) ^ 2 / 3) := by
  let w := 1 - t
  have hc : Continuous (scaledLoss t x) := by unfold scaledLoss relu; fun_prop
  have hlo :
      (∫ y in 0..x, scaledLoss t x y) =
        ∫ y in 0..x, (t ^ 2 + 1) * y ^ 2 + (2 * w * t * x) * y + w ^ 2 * x ^ 2 :=
    integral_congr_of_le hx.1 (by
      intro y hy
      rw [scaledLoss_of_le _ _ _ ht hy.2]
      dsimp [w]
      ring)
  have hhi :
      (∫ y in x..1, scaledLoss t x y) =
        ∫ y in x..1, w ^ 2 * y ^ 2 + (2 * w * t * x) * y + (1 + t ^ 2) * x ^ 2 :=
    integral_congr_of_le hx.2 (by
      intro y hy
      rw [scaledLoss_of_ge _ _ _ ht hy.1]
      dsimp [w]
      ring)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 x) (hc.intervalIntegrable (μ := volume) x 1), hlo, hhi,
    integral_quadratic, integral_quadratic]
  dsimp [w]
  ring

private theorem scaled_square (t : ℝ) (ht : 0 ≤ t) :
    (∫ x in 0..1, ∫ y in 0..1, scaledLoss t x y) = 2 / 3 - t / 2 + t ^ 2 / 6 := by
  calc
    _ = ∫ x in 0..1, (2 / 3) * ((1 - t) ^ 2 - (1 + t ^ 2)) * x ^ 3 +
        ((1 + t ^ 2) * x ^ 2 + (1 - t) * t * x + (1 - t) ^ 2 / 3) :=
      integral_congr_of_le zero_le_one (fun x hx => scaled_inner t x ht hx)
    _ = _ := by
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul, integral_pow, integral_quadratic]
      ring

/-- Exact integrated loss for the zero-bias opposite pair at scale `t`. -/
theorem scaled_pair_expectation (s t : ℝ) (ht : 0 ≤ t) :
    pairExpectation s (scaledLoss t) =
      2 * s * (1 - s) * (1 - t) ^ 2 / 3 +
        (1 - s) ^ 2 * (2 / 3 - t / 2 + t ^ 2 / 6) := by
  have hswap : (∫ x in 0..1, scaledLoss t 0 x) = ∫ x in 0..1, scaledLoss t x 0 := by
    congr 1
    funext x
    unfold scaledLoss
    rw [add_comm]
  rw [pairExpectation, hswap, scaled_axis t ht, scaled_square t ht]
  simp [scaledLoss, relu]
  ring

def optimalScale (s : ℝ) : ℝ := 1 + (1 - s) / (2 * (1 + 3 * s))

private theorem optimalScale_nonneg (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    0 ≤ optimalScale s := by
  have hq : 0 < 1 - s := sub_pos.mpr hs'
  unfold optimalScale
  positivity

theorem scaled_pair_optimal_value (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    pairExpectation s (scaledLoss (optimalScale s)) =
      (1 - s) ^ 2 / 3 - (1 - s) ^ 3 / (24 * (1 + 3 * s)) := by
  have hd : 1 + 3 * s ≠ 0 := by positivity
  rw [scaled_pair_expectation s _ (optimalScale_nonneg s hs hs')]
  unfold optimalScale
  field_simp
  ring

theorem scaled_pair_strict (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    pairExpectation s (scaledLoss (optimalScale s)) < (1 - s) ^ 2 / 3 := by
  rw [scaled_pair_optimal_value s hs hs']
  have hq : 0 < 1 - s := sub_pos.mpr hs'
  exact sub_lt_self _ (by positivity)

/-- Loss of a tied single-axis encoder and ReLU decoder on two features. -/
def tiedLoss (w₁ w₂ b₁ b₂ x y : ℝ) : ℝ :=
  let h := w₁ * x + w₂ * y
  (x - relu (w₁ * h + b₁)) ^ 2 + (y - relu (w₂ * h + b₂)) ^ 2

private theorem tiedLoss_opposite (t b : ℝ) (ht : 0 ≤ t) :
    tiedLoss (Real.sqrt t) (-Real.sqrt t) b b =
      fun x y => (x - relu (t * (x - y) + b)) ^ 2 +
        (y - relu (t * (y - x) + b)) ^ 2 := by
  let w := Real.sqrt t
  have hw : w ^ 2 = t := Real.sq_sqrt ht
  funext x y
  have h₁ : w * (w * x + -w * y) = t * (x - y) := by rw [← hw]; ring
  have h₂ : -w * (w * x + -w * y) = t * (y - x) := by rw [← hw]; ring
  change (x - relu (w * (w * x + -w * y) + b)) ^ 2 +
    (y - relu (-w * (w * x + -w * y) + b)) ^ 2 = _
  rw [h₁, h₂]

/-- O49's two-feature witness can be chosen to beat both proposed losses. -/
theorem o49_pair_witness (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    ∃ w b : ℝ, 0 < w ∧
      pairExpectation s (tiedLoss w (-w) b b) <
        min (variance s) ((1 - s) ^ 2 / 3) := by
  by_cases h : variance s ≤ (1 - s) ^ 2 / 3
  · refine ⟨Real.sqrt (1 / 2), (1 - s) / 2, by positivity, ?_⟩
    rw [min_eq_left h, tiedLoss_opposite _ _ (by norm_num)]
    have hclip :
        (fun x y : ℝ => (x - relu (1 / 2 * (x - y) + (1 - s) / 2)) ^ 2 +
          (y - relu (1 / 2 * (y - x) + (1 - s) / 2)) ^ 2) = clippedLoss (1 - s) := by
      funext x y
      have h₁ : 1 / 2 * (x - y) + (1 - s) / 2 = (1 - s + (x - y)) / 2 := by ring
      have h₂ : 1 / 2 * (y - x) + (1 - s) / 2 = (1 - s + (y - x)) / 2 := by ring
      simp only [clippedLoss, h₁, h₂]
    rw [hclip]
    exact clipped_pair_strict s hs hs'
  · refine ⟨Real.sqrt (optimalScale s), 0, ?_, ?_⟩
    · have hq : 0 < 1 - s := sub_pos.mpr hs'
      unfold optimalScale
      positivity
    · rw [min_eq_right (le_of_not_ge h),
        tiedLoss_opposite _ _ (optimalScale_nonneg s hs hs')]
      simpa only [add_zero, scaledLoss] using scaled_pair_strict s hs hs'

/-- Summing independent copies gives the strict O49 block loss comparison.
`extra` counts coordinates predicted by their mean. -/
theorem o49_block_witness (s : ℝ) (hs : 0 < s) (hs' : s < 1)
    (n extra : ℕ) (hn : 0 < n) :
    ∃ w b : ℝ, 0 < w ∧
      (n : ℝ) * pairExpectation s (tiedLoss w (-w) b b) + (extra : ℝ) * variance s <
        min (((n : ℝ) + extra) * variance s)
          ((n : ℝ) * ((1 - s) ^ 2 / 3) + (extra : ℝ) * variance s) := by
  obtain ⟨w, b, hw, hab⟩ := o49_pair_witness s hs hs'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨w, b, hw, lt_min ?_ ?_⟩
  · rw [add_mul]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (hab.trans_le (min_le_left _ _)) hn') _
  · exact add_lt_add_right (mul_lt_mul_of_pos_left (hab.trans_le (min_le_right _ _)) hn') _

/-- ReLU encoder rows with one shared anchor and one opposite feature pair. -/
def anchoredHidden (e x y z : ℝ) : ℝ :=
  relu (x + e * (y - z) + e)

/-- Squared alignment of the row `(1,e,-e)` when `0 < e < 1`. -/
def anchoredAlignment (e : ℝ) : ℝ := 1 / (1 + 2 * e ^ 2)

theorem anchored_row_alignment (e : ℝ) (he : 0 < e) (he' : e < 1) :
    max (1 : ℝ) (max (e ^ 2) ((-e) ^ 2)) / (1 + e ^ 2 + (-e) ^ 2) =
      anchoredAlignment e := by
  have he_sq : e ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he'.le) (add_nonneg zero_le_one he.le)]
  rw [neg_sq, max_self, max_eq_left he_sq, anchoredAlignment]
  congr 1
  ring

/-- The shared anchor allows exact recovery of the contrast before clipping. -/
theorem anchored_contrast (e x y z : ℝ) (he : 0 < e) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : z ≤ 1) :
    (anchoredHidden e x y z - relu x - e) / e = y - z := by
  have h : 0 ≤ x + e * (y - z) + e := by
    have hmul : 0 ≤ e * (y - z + 1) := mul_nonneg he.le (by linarith)
    linarith
  rw [anchoredHidden, relu, max_eq_right h, relu, max_eq_right hx]
  apply (div_eq_iff (ne_of_gt he)).2
  ring

/-- The explicit decoder for an anchored pair. -/
def anchoredPairLoss (q e x y z : ℝ) : ℝ :=
  let contrast := (anchoredHidden e x y z - relu x - e) / e
  (y - relu ((q + contrast) / 2)) ^ 2 + (z - relu ((q - contrast) / 2)) ^ 2

theorem anchored_pair_loss (q e x y z : ℝ) (he : 0 < e) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : z ≤ 1) :
    anchoredPairLoss q e x y z = clippedLoss q y z := by
  simp only [anchoredPairLoss, anchored_contrast e x y z he hx hy hz, clippedLoss]
  have h : q - (y - z) = q + (z - y) := by ring
  rw [h]

/-- The alignment constraint can be met with a nonzero contrast weight. -/
theorem anchored_alignment_feasible (δ : ℝ) (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ 1 - δ ≤ anchoredAlignment e := by
  let e : ℝ := min (1 / 2) (δ / 4)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have heHalf : e ≤ 1 / 2 := min_le_left _ _
  have heδ : e ≤ δ / 4 := min_le_right _ _
  have hδe : 2 * e ^ 2 ≤ δ := by
    nlinarith [mul_nonneg he.le (show 0 ≤ 1 / 2 - e by linarith)]
  refine ⟨e, he, by linarith, ?_⟩
  unfold anchoredAlignment
  apply (le_div_iff₀ (by positivity : 0 < 1 + 2 * e ^ 2)).2
  nlinarith [mul_nonneg hδ.le (sq_nonneg e)]

/-- O48's block loss bound with `r` pairs and `extra` mean-predicted coordinates. -/
theorem o48_block_bound (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) (r extra : ℕ) :
    (r : ℝ) * pairExpectation s (clippedLoss (1 - s)) + (extra : ℝ) * variance s ≤
      ((r : ℝ) + extra) * variance s - (r : ℝ) * (1 - s) * s ^ 4 / 6 := by
  have h := add_le_add_right
    (mul_le_mul_of_nonneg_left (clipped_pair_bound s hs hs') (Nat.cast_nonneg r))
    ((extra : ℝ) * variance s)
  convert h using 1; ring

theorem o48_block_strict (s : ℝ) (hs : 0 < s) (hs' : s < 1)
    (r extra : ℕ) (hr : 0 < r) :
    (r : ℝ) * pairExpectation s (clippedLoss (1 - s)) + (extra : ℝ) * variance s <
      ((r : ℝ) + extra) * variance s := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hq : 0 < 1 - s := sub_pos.mpr hs'
  exact (o48_block_bound s hs.le hs'.le r extra).trans_lt (sub_lt_self _ (by positivity))

/-- For `2 ≤ k < m`, the number of available pairs is positive, and the
gap from the aligned baseline holds at every positive alignment tolerance. -/
theorem o48_near_alignment_witness (s δ : ℝ) (hs : 0 < s) (hs' : s < 1)
    (hδ : 0 < δ) (k m : ℕ) (hk : 2 ≤ k) (hkm : k < m) :
    let r := min (k - 1) (m - k)
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ 1 - δ ≤ anchoredAlignment e ∧
      (∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → z ≤ 1 →
        anchoredPairLoss (1 - s) e x y z = clippedLoss (1 - s) y z) ∧
      (r : ℝ) * pairExpectation s (clippedLoss (1 - s)) +
        ((m - k - r : ℕ) : ℝ) * variance s ≤
        ((m - k : ℕ) : ℝ) * variance s - (r : ℝ) * (1 - s) * s ^ 4 / 6 ∧
      ((m - k : ℕ) : ℝ) * variance s - (r : ℝ) * (1 - s) * s ^ 4 / 6 <
        ((m - k : ℕ) : ℝ) * variance s := by
  let r := min (k - 1) (m - k)
  dsimp only
  have hr : 0 < r := lt_min (Nat.sub_pos_of_lt (by omega)) (Nat.sub_pos_of_lt hkm)
  have hr_le : r ≤ m - k := min_le_right _ _
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hq : 0 < 1 - s := sub_pos.mpr hs'
  obtain ⟨e, he, he', hea⟩ := anchored_alignment_feasible δ hδ
  refine ⟨e, he, he', hea, fun x y z hx hy hz =>
    anchored_pair_loss (1 - s) e x y z he hx hy hz, ?_, sub_lt_self _ (by positivity)⟩
  have hcount : (r : ℝ) + ((m - k - r : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le hr_le)
  simpa only [hcount] using o48_block_bound s hs.le hs'.le r (m - k - r)

#print axioms integral_clipped_loss_le_of_affine_control
#print axioms clipped_pair_bound
#print axioms scaled_pair_expectation
#print axioms o49_block_witness
#print axioms anchored_contrast
#print axioms anchored_row_alignment
#print axioms anchored_alignment_feasible
#print axioms o48_near_alignment_witness

end

end MAIS
