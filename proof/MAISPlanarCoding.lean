module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic

@[expose] public section

/-!
# Planar singleton coding for MAIS O45

The two independent coordinate differences have a common mass at zero and
an even affine density on each half of the interval `[-1, 1]`.
-/

open Set
open scoped Interval

namespace MAIS.Planar

noncomputable section

/-- Gain over the zero code before maximizing over the coefficient of a unit ray. -/
def coefficientGain (margin coefficient : ℝ) : ℝ :=
  2 * coefficient * margin - coefficient ^ 2

/-- The nonnegative scalar code attains the clipped-square gain. -/
theorem coefficientGain_max (m : ℝ) :
    (∀ t ≥ 0, coefficientGain m t ≤ (max 0 m) ^ 2) ∧
    coefficientGain m (max 0 m) = (max 0 m) ^ 2 := by
  constructor
  · intro t ht
    by_cases hm : 0 ≤ m
    · rw [max_eq_right hm]
      unfold coefficientGain
      nlinarith [sq_nonneg (m - t)]
    · rw [max_eq_left (le_of_not_ge hm)]
      unfold coefficientGain
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_ge hm), sq_nonneg t]
  · by_cases hm : 0 ≤ m
    · rw [max_eq_right hm]
      unfold coefficientGain
      ring
    · simp [coefficientGain, max_eq_left (le_of_not_ge hm)]

/-- The singleton gain for the unit ray `(a,b)` and input `(x,y)`. -/
def rayGain (τ a b x y : ℝ) : ℝ :=
  (max 0 (a * x + b * y - τ)) ^ 2


/-- The clipped gain is the maximum actual squared-loss reduction with an
`ℓ₁` penalty of `2 * τ` and one nonnegative unit-ray coefficient. -/
theorem rayGain_max {τ a b x y : ℝ} (hunit : a ^ 2 + b ^ 2 = 1) :
    let gain := fun t : ℝ =>
      x ^ 2 + y ^ 2 - ((x - t * a) ^ 2 + (y - t * b) ^ 2 + 2 * τ * t)
    (∀ t ≥ 0, gain t ≤ rayGain τ a b x y) ∧
      gain (max 0 (a * x + b * y - τ)) = rayGain τ a b x y := by
  let m := a * x + b * y - τ
  have hexpand (t : ℝ) :
      x ^ 2 + y ^ 2 - ((x - t * a) ^ 2 + (y - t * b) ^ 2 + 2 * τ * t) =
        coefficientGain m t := by
    unfold coefficientGain m
    linear_combination -(t ^ 2) * hunit
  dsimp
  simp_rw [hexpand]
  exact coefficientGain_max m
/-- On the signed square, a nonnegative ray cannot activate outside its open
quadrant when both ray coordinates are bounded by one. In particular, input
mass on either coordinate axis contributes zero. -/
theorem rayGain_zero_of_nonpos_coordinate {τ a b x y : ℝ}
    (hτ : 1 ≤ τ) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hx : x ≤ 1) (hy : y ≤ 1) (h : x ≤ 0 ∨ y ≤ 0) :
    rayGain τ a b x y = 0 := by
  have hax := mul_le_of_le_one_right ha.1 hx
  have hby := mul_le_of_le_one_right hb.1 hy
  rcases h with hx' | hy'
  · have hx'' := mul_nonpos_of_nonneg_of_nonpos ha.1 hx'
    have hz : a * x + b * y - τ ≤ 0 := by linarith [hb.2]
    simp [rayGain, max_eq_left hz]
  · have hy'' := mul_nonpos_of_nonneg_of_nonpos hb.1 hy'
    have hz : a * x + b * y - τ ≤ 0 := by linarith [ha.2]
    simp [rayGain, max_eq_left hz]

/-- The positive-half density of one sparse coordinate difference, evaluated
at a nonnegative displacement. -/
def halfDensity (s x : ℝ) : ℝ :=
  (1 - s) * (1 - (1 - s) * x)

/-- Integrating one coordinate against the atom and the two half-densities of
a sparse coordinate difference. The parameter `s` is the inactive mass of
one original coordinate. -/
def differenceExpectation (s : ℝ) (f : ℝ → ℝ) : ℝ :=
  s ^ 2 * f 0 +
  (∫ x in 0..1, halfDensity s x * f x) +
  (∫ x in 0..1, halfDensity s x * f (-x))

/-- Integrating one original sparse-uniform coordinate. -/
def sparseExpectation (s : ℝ) (f : ℝ → ℝ) : ℝ :=
  s * f 0 + (1 - s) * ∫ x in 0..1, f x

private theorem integral_primitive_unit {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0 : ℝ)..1, ∫ y in 0..x, f y) = ∫ x in (0 : ℝ)..1, (1 - x) * f x := by
  let F := fun x : ℝ => ∫ y in (0 : ℝ)..x, f y
  have hF (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hcF := (intervalIntegral.differentiable_integral_of_continuous (a := 0) hf).continuous
  have hlin (x : ℝ) : HasDerivAt (fun y : ℝ => 1 - y) (-1 : ℝ) x := by
    simpa [Pi.sub_def, id_eq] using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hbyparts := intervalIntegral.integral_deriv_mul_eq_sub
    (a := (0 : ℝ)) (b := 1) (u := fun x : ℝ => 1 - x)
    (v := F) (u' := fun _ => (-1 : ℝ)) (v' := f)
    (fun x _ => hlin x) (fun x _ => hF x)
    (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hzero : (∫ x in (0 : ℝ)..1, (1 - x) * f x - F x) = 0 := by
    simpa [F, sub_eq_add_neg, add_comm] using hbyparts
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (hcF.intervalIntegrable 0 1)] at hzero
  exact (sub_eq_zero.mp hzero).symm

private theorem uniform_difference {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (x - y)) =
      (∫ x in (0 : ℝ)..1, (1 - x) * f x) + (∫ x in (0 : ℝ)..1, (1 - x) * f (-x)) := by
  let F := fun x : ℝ => ∫ y in (0 : ℝ)..x, f y
  let G := fun x : ℝ => ∫ y in (0 : ℝ)..x, f (-y)
  have hfneg : Continuous (fun y : ℝ => f (-y)) := hf.comp continuous_neg
  have hcF := (intervalIntegral.differentiable_integral_of_continuous (a := 0) hf).continuous
  have hcG := (intervalIntegral.differentiable_integral_of_continuous (a := 0) hfneg).continuous
  have hreflect : (∫ x in (0 : ℝ)..1, G (1 - x)) = ∫ x in (0 : ℝ)..1, G x := by
    simp [intervalIntegral.integral_comp_sub_left]
  have inner (x : ℝ) :
      (∫ y in (0 : ℝ)..1, f (x - y)) = F x + G (1 - x) := by
    rw [intervalIntegral.integral_comp_sub_left, sub_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (x - 1) 0) (hf.intervalIntegrable 0 x)]
    have hG : G (1 - x) = ∫ y in (x - 1)..0, f y := by
      dsimp [G]
      simpa only [zero_sub, sub_zero, neg_sub] using
        (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 - x) f 0)
    rw [hG, add_comm]
  simp_rw [inner]
  have hcGref : Continuous (fun x : ℝ => G (1 - x)) := hcG.comp (by fun_prop)
  rw [intervalIntegral.integral_add (f := F) (g := fun x => G (1 - x))
      (hcF.intervalIntegrable 0 1) (hcGref.intervalIntegrable 0 1), hreflect]
  rw [show F = (fun x : ℝ => ∫ y in (0 : ℝ)..x, f y) by rfl, integral_primitive_unit hf]
  rw [show G = (fun x : ℝ => ∫ y in (0 : ℝ)..x, f (-y)) by rfl, integral_primitive_unit hfneg]

/-- The atom and affine half-densities are derived by subtracting two
independent sparse-uniform coordinates. -/
theorem differenceExpectation_eq_sparsePair (s : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    differenceExpectation s f =
      sparseExpectation s (fun x => sparseExpectation s (fun y => f (x - y))) := by
  let q := 1 - s
  let H := fun x : ℝ => ∫ y in (0 : ℝ)..1, f (x - y)
  have hfneg : Continuous (fun x : ℝ => f (-x)) := hf.comp continuous_neg
  have hprim := (intervalIntegral.differentiable_integral_of_continuous (a := 0) hf).continuous
  have hcH : Continuous H := by
    have heq : H = fun x => (∫ y in (0 : ℝ)..x, f y) -
        (∫ y in (0 : ℝ)..(x - 1), f y) := by
      funext x
      dsimp [H]
      rw [intervalIntegral.integral_comp_sub_left, sub_zero,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable 0 (x - 1)) (hf.intervalIntegrable (x - 1) x)]
      ring
    rw [heq]
    exact hprim.sub (hprim.comp (by fun_prop))
  have hpos : (∫ x in (0 : ℝ)..1, halfDensity s x * f x) =
      s * q * (∫ x in (0 : ℝ)..1, f x) +
        q ^ 2 * (∫ x in (0 : ℝ)..1, (1 - x) * f x) := by
    have hsplit (x : ℝ) : halfDensity s x * f x =
        s * q * f x + q ^ 2 * ((1 - x) * f x) := by unfold halfDensity q; ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hneg : (∫ x in (0 : ℝ)..1, halfDensity s x * f (-x)) =
      s * q * (∫ x in (0 : ℝ)..1, f (-x)) +
        q ^ 2 * (∫ x in (0 : ℝ)..1, (1 - x) * f (-x)) := by
    have hsplit (x : ℝ) : halfDensity s x * f (-x) =
        s * q * f (-x) + q ^ 2 * ((1 - x) * f (-x)) := by unfold halfDensity q; ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  unfold differenceExpectation
  rw [hpos, hneg]
  change _ = s * (s * f (0 - 0) + q * (∫ y in (0 : ℝ)..1, f (0 - y))) +
    q * (∫ x in (0 : ℝ)..1, s * f (x - 0) + q * H x)
  simp only [zero_sub, sub_zero]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop : Continuous (fun x => s * f x)) 0 1)
      (Continuous.intervalIntegrable (by fun_prop : Continuous (fun x => q * H x)) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  dsimp [H]
  rw [uniform_difference hf]
  ring
/-- Expected gain under two independent sparse coordinate differences. -/
def expectedRayGain (s τ a b : ℝ) : ℝ :=
  differenceExpectation s (fun x =>
    differenceExpectation s (fun y => rayGain τ a b x y))


private theorem continuous_interval_unit {f : ℝ → ℝ → ℝ}
    (hf : Continuous f.uncurry) :
    Continuous (fun x => ∫ y in (0 : ℝ)..1, f x y) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous hf isCompact_Icc

private theorem continuous_expected_difference (s τ a b : ℝ) :
    Continuous (fun x => differenceExpectation s (fun y => rayGain τ a b x y)) := by
  unfold differenceExpectation
  apply Continuous.add
  · apply Continuous.add
    · change Continuous (fun x => s ^ 2 * rayGain τ a b x 0)
      unfold rayGain
      fun_prop
    · apply continuous_interval_unit
      unfold Function.uncurry halfDensity rayGain
      fun_prop
  · apply continuous_interval_unit
    unfold Function.uncurry halfDensity rayGain
    fun_prop

/-- The gain expectation is the iterated expectation over the four original
independent sparse-uniform coordinates. -/
theorem expectedRayGain_eq_sparseCoordinates (s τ a b : ℝ) :
    expectedRayGain s τ a b =
      sparseExpectation s (fun x₁ => sparseExpectation s (fun x₂ =>
        sparseExpectation s (fun y₁ => sparseExpectation s (fun y₂ =>
          rayGain τ a b (x₁ - x₂) (y₁ - y₂))))) := by
  unfold expectedRayGain
  rw [differenceExpectation_eq_sparsePair s (continuous_expected_difference s τ a b)]
  have h (x : ℝ) : Continuous (fun y => rayGain τ a b x y) := by
    unfold rayGain
    fun_prop
  simp_rw [differenceExpectation_eq_sparsePair s (h _)]
/-- The same expected gain in deficit coordinates from the positive corner. -/
def cornerGain (s τ a b : ℝ) : ℝ :=
  let q := 1 - s
  let c := a + b - τ
  q ^ 2 * ∫ v in 0..1, (s + q * v) *
    ∫ w in 0..1, (max 0 (c - a * v - b * w)) ^ 2 * (s + q * w)

private theorem differenceExpectation_of_positive {s : ℝ} {f : ℝ → ℝ}
    (h : ∀ x ∈ Icc (-1) 0, f x = 0) :
    differenceExpectation s f = ∫ x in 0..1, halfDensity s x * f x := by
  unfold differenceExpectation
  have h0 : f 0 = 0 := h 0 (by constructor <;> norm_num)
  have hneg : (∫ x in 0..1, halfDensity s x * f (-x)) = 0 := by
    trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      dsimp
      rw [h (-x) (by constructor <;> linarith [hx.1, hx.2]), mul_zero]
    · simp
  simp [h0, hneg]

theorem expectedRayGain_eq_cornerGain {s τ a b : ℝ}
    (hτ : 1 ≤ τ) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    expectedRayGain s τ a b = cornerGain s τ a b := by
  have hinner (x : ℝ) (hx : x ≤ 1) :
      differenceExpectation s (fun y => rayGain τ a b x y) =
        ∫ y in 0..1, halfDensity s y * rayGain τ a b x y := by
    apply differenceExpectation_of_positive
    intro y hy
    exact rayGain_zero_of_nonpos_coordinate hτ ha hb hx (by linarith [hy.2]) (Or.inr hy.2)
  have houter (x : ℝ) (hx : x ∈ Icc (-1) 0) :
      differenceExpectation s (fun y => rayGain τ a b x y) = 0 := by
    rw [hinner x (by linarith [hx.2])]
    trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
    · apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le zero_le_one] at hy
      dsimp
      rw [rayGain_zero_of_nonpos_coordinate hτ ha hb (by linarith [hx.2]) hy.2 (Or.inl hx.2),
        mul_zero]
    · simp
  unfold expectedRayGain
  rw [differenceExpectation_of_positive houter]
  trans ∫ x in 0..1, halfDensity s x *
    ∫ y in 0..1, halfDensity s y * rayGain τ a b x y
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    dsimp
    rw [hinner x hx.2]
  unfold cornerGain
  let F := fun v : ℝ => halfDensity s (1 - v) *
    ∫ w in 0..1, halfDensity s (1 - w) * rayGain τ a b (1 - v) (1 - w)
  have hreflect (f : ℝ → ℝ) :
      (∫ x in 0..1, f (1 - x)) = ∫ x in 0..1, f x := by
    simp [intervalIntegral.integral_comp_sub_left]
  calc
    _ = ∫ v in 0..1, F (1 - v) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [F]
      rw [sub_sub_cancel]
      congr 1
      exact (hreflect (fun y => halfDensity s y * rayGain τ a b x y)).symm
    _ = ∫ v in 0..1, F v := hreflect F
    _ = _ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v _
      dsimp [F]
      have hdensity (z : ℝ) : halfDensity s (1 - z) = (1 - s) * (s + (1 - s) * z) := by
        unfold halfDensity
        ring
      have hinner' :
          (∫ w in 0..1, halfDensity s (1 - w) * rayGain τ a b (1 - v) (1 - w)) =
            (1 - s) * ∫ w in 0..1,
              (max 0 (a + b - τ - a * v - b * w)) ^ 2 * (s + (1 - s) * w) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro w _
        dsimp
        rw [hdensity, rayGain,
          show a * (1 - v) + b * (1 - w) - τ = a + b - τ - a * v - b * w by ring]
        ring
      rw [hdensity, hinner']
      ring

private theorem weighted_monomial (n : ℕ) (d s t : ℝ) :
    (∫ x in 0..d, x ^ n * (s + t * (d - x))) =
      (s + t * d) * (d ^ (n + 1) / (n + 1 : ℝ)) -
        t * (d ^ (n + 2) / (n + 2 : ℝ)) := by
  trans ∫ x in 0..d, (s + t * d) * x ^ n - t * x ^ (n + 1)
  · apply intervalIntegral.integral_congr
    intro x _
    dsimp
    rw [pow_succ]
    ring
  rw [intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  push_cast
  simp [zero_pow, show (n + 1 + 1 : ℕ) = n + 2 by omega, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]

private theorem integrate_clipped_power (n : ℕ) (hn : n ≠ 0) {d b : ℝ}
    (hb : 0 < b) (hdb : d ≤ b) (s q : ℝ) :
    let D := max 0 d
    (∫ x in 0..1, (max 0 (d - b * x)) ^ n * (s + q * x)) =
      b⁻¹ * ((s + (q / b) * D) * (D ^ (n + 1) / (n + 1 : ℝ)) -
        (q / b) * (D ^ (n + 2) / (n + 2 : ℝ))) := by
  by_cases hd : d ≤ 0
  · dsimp
    rw [max_eq_left hd]
    trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      have hzero : d - b * x ≤ 0 := by linarith [mul_nonneg hb.le hx.1]
      simp [max_eq_left hzero, zero_pow hn]
    · simp [zero_pow]
  have hd' : 0 < d := lt_of_not_ge hd
  dsimp
  rw [max_eq_right hd'.le]
  have ht0 : 0 ≤ d / b := div_nonneg hd'.le hb.le
  have ht1 : d / b ≤ 1 := (div_le_iff₀ hb).2 (by simpa using hdb)
  let g := fun x : ℝ => (max 0 (d - b * x)) ^ n * (s + q * x)
  have cg : Continuous g := by dsimp [g]; fun_prop
  change (∫ x in 0..1, g x) = _
  have htail : (∫ x in (d / b)..1, g x) = 0 := by
    trans ∫ _ in (d / b)..1, (0 : ℝ)
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le ht1] at hx
      have hzero : d - b * x ≤ 0 := by
        have hh := (div_le_iff₀ hb).1 hx.1
        linarith
      simp [g, max_eq_left hzero, zero_pow hn]
    · simp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cg.intervalIntegrable 0 (d / b)) (cg.intervalIntegrable (d / b) 1), htail, add_zero]
  let f := fun y : ℝ => y ^ n * (s + q / b * (d - y))
  calc
    _ = ∫ x in 0..(d / b), f (d - b * x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le ht0] at hx
      have hpos : 0 ≤ d - b * x := by
        have hh := (le_div_iff₀ hb).1 hx.2
        linarith
      dsimp [g, f]
      rw [max_eq_right hpos]
      congr 2
      field_simp
      ring
    _ = b⁻¹ * (∫ y in 0..d, f y) := by
      rw [intervalIntegral.integral_comp_sub_mul f hb.ne',
        show b * (d / b) = d by field_simp]
      simp [smul_eq_mul]
    _ = _ := by rw [weighted_monomial]

/-- Integral over the active triangle in a unit corner, including the inactive
case through the clipped corner deficit. -/
theorem cornerGain_formula {s τ a b : ℝ}
    (hτ : 1 ≤ τ) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    let q := 1 - s
    let c := max 0 (a + b - τ)
    let k := a * b
    cornerGain s τ a b =
      q ^ 2 * (s ^ 2 * c ^ 4 / (12 * k) +
        s * q * (a + b) * c ^ 5 / (60 * k ^ 2) +
        q ^ 2 * c ^ 6 / (360 * k ^ 2)) := by
  dsimp
  let q := 1 - s
  let c := a + b - τ
  change cornerGain s τ a b =
    q ^ 2 * (s ^ 2 * (max 0 c) ^ 4 / (12 * (a * b)) +
      s * q * (a + b) * (max 0 c) ^ 5 / (60 * (a * b) ^ 2) +
      q ^ 2 * (max 0 c) ^ 6 / (360 * (a * b) ^ 2))
  have hca : c ≤ a := by dsimp [c]; linarith [hb.2]
  have hcb : c ≤ b := by dsimp [c]; linarith [ha.2]
  by_cases hc : c ≤ 0
  · rw [max_eq_left hc]
    change q ^ 2 * (∫ v in 0..1, (s + q * v) *
      ∫ w in 0..1, (max 0 (c - a * v - b * w)) ^ 2 * (s + q * w)) = _
    have hzero : (∫ v in 0..1, (s + q * v) *
        ∫ w in 0..1, (max 0 (c - a * v - b * w)) ^ 2 * (s + q * w)) = 0 := by
      trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
      · apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le zero_le_one] at hv
        have hz : (∫ w in 0..1, (max 0 (c - a * v - b * w)) ^ 2 * (s + q * w)) = 0 := by
          trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
          · apply intervalIntegral.integral_congr
            intro w hw
            rw [uIcc_of_le zero_le_one] at hw
            have h : c - a * v - b * w ≤ 0 := by
              linarith [mul_nonneg ha.1 hv.1, mul_nonneg hb.1 hw.1]
            simp [max_eq_left h]
          · simp
        simp [hz]
      · simp
    simp [hzero]
  have hc' : 0 < c := lt_of_not_ge hc
  have ha' : 0 < a := hc'.trans_le hca
  have hb' : 0 < b := hc'.trans_le hcb
  rw [max_eq_right hc'.le]
  change q ^ 2 * (∫ v in 0..1, (s + q * v) *
      ∫ w in 0..1, (max 0 (c - a * v - b * w)) ^ 2 * (s + q * w)) = _
  congr 1
  have hinner {v : ℝ} (hv : 0 ≤ v) :
      (∫ w in 0..1, (max 0 (c - a * v - b * w)) ^ 2 * (s + q * w)) =
        s / (3 * b) * (max 0 (c - a * v)) ^ 3 +
          q / (12 * b ^ 2) * (max 0 (c - a * v)) ^ 4 := by
    have hbnd : c - a * v ≤ b := by linarith [mul_nonneg ha.1 hv]
    rw [integrate_clipped_power 2 (by decide) hb' hbnd]
    norm_num
    field_simp
    ring
  calc
    _ = ∫ v in 0..1,
        s / (3 * b) * ((max 0 (c - a * v)) ^ 3 * (s + q * v)) +
          q / (12 * b ^ 2) * ((max 0 (c - a * v)) ^ 4 * (s + q * v)) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le zero_le_one] at hv
      dsimp
      rw [hinner hv.1]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add
          (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integrate_clipped_power 3 (by decide) ha' hca,
        integrate_clipped_power 4 (by decide) ha' hca,
        max_eq_right hc'.le]
      norm_num
      field_simp
      ring


theorem expectedRayGain_formula {s τ a b : ℝ}
    (hτ : 1 ≤ τ) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    let q := 1 - s
    let c := max 0 (a + b - τ)
    let k := a * b
    expectedRayGain s τ a b =
      q ^ 2 * (s ^ 2 * c ^ 4 / (12 * k) +
        s * q * (a + b) * c ^ 5 / (60 * k ^ 2) +
        q ^ 2 * c ^ 6 / (360 * k ^ 2)) :=
  (expectedRayGain_eq_cornerGain hτ ha hb).trans (cornerGain_formula hτ ha hb)

def firstKernel (τ p : ℝ) : ℝ :=
  (p - τ) ^ 4 / (p ^ 2 - 1)

def secondKernel (τ p : ℝ) : ℝ :=
  (p - τ) ^ 5 / (p ^ 2 - 1) ^ 2

/-- The closed form as a function of the coordinate sum of an active unit ray. -/
def activeGain (s τ p : ℝ) : ℝ :=
  let q := 1 - s
  q ^ 2 * (s ^ 2 / 6 * firstKernel τ p +
    (s * q / 15 * p + q ^ 2 / 90 * (p - τ)) * secondKernel τ p)

private theorem denominator_pos {τ p : ℝ} (hτ : 1 ≤ τ) (hp : τ < p) :
    0 < p ^ 2 - 1 := by
  have h := hτ.trans_lt hp
  nlinarith [mul_pos (sub_pos.2 h) (show 0 < p + 1 by linarith)]

private theorem firstKernel_hasDerivAt {τ p : ℝ} (h : p ^ 2 - 1 ≠ 0) :
    HasDerivAt (firstKernel τ)
      ((p - τ) ^ 3 * (4 * (p ^ 2 - 1) - 2 * p * (p - τ)) / (p ^ 2 - 1) ^ 2) p := by
  have hp := hasDerivAt_id p
  unfold firstKernel
  convert (((hp.sub_const τ).pow 4).div ((hp.pow 2).sub_const 1) h) using 1
  all_goals first | (funext x; simp [Pi.div_apply, Pi.pow_apply, id_eq]) | (simp only [id_eq, Pi.pow_apply]; ring)

private theorem secondKernel_hasDerivAt {τ p : ℝ} (h : p ^ 2 - 1 ≠ 0) :
    HasDerivAt (secondKernel τ)
      ((p - τ) ^ 4 * (5 * (p ^ 2 - 1) - 4 * p * (p - τ)) / (p ^ 2 - 1) ^ 3) p := by
  have hp := hasDerivAt_id p
  unfold secondKernel
  convert (((hp.sub_const τ).pow 5).div (((hp.pow 2).sub_const 1).pow 2) (pow_ne_zero 2 h))
    using 1
  all_goals first | (funext x; simp [Pi.div_apply, Pi.pow_apply, id_eq]) | (simp only [id_eq, Pi.pow_apply]; field_simp; ring)

private theorem firstKernel_strictMonoOn {τ : ℝ} (hτ : 1 ≤ τ) :
    StrictMonoOn (firstKernel τ) (Ioi τ) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi τ)
  · intro p hp
    exact (firstKernel_hasDerivAt (denominator_pos hτ hp).ne').continuousAt.continuousWithinAt
  · intro p hp
    rw [interior_Ioi] at hp
    rw [(firstKernel_hasDerivAt (denominator_pos hτ hp).ne').deriv]
    have hp1 : 1 < p := hτ.trans_lt hp
    have hfactor : 0 < 4 * (p ^ 2 - 1) - 2 * p * (p - τ) := by
      rw [show 4 * (p ^ 2 - 1) - 2 * p * (p - τ) =
        2 * (p + 2) * (p - 1) + 2 * p * (τ - 1) by ring]
      have h1 := mul_pos (show 0 < 2 * (p + 2) by linarith) (sub_pos.2 hp1)
      have h2 := mul_nonneg (show 0 ≤ 2 * p by linarith) (sub_nonneg.2 hτ)
      exact add_pos_of_pos_of_nonneg h1 h2
    exact div_pos (mul_pos (pow_pos (sub_pos.2 hp) _) hfactor)
      (pow_pos (denominator_pos hτ hp) _)

private theorem secondKernel_strictMonoOn {τ : ℝ} (hτ : 1 ≤ τ) :
    StrictMonoOn (secondKernel τ) (Ioi τ) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi τ)
  · intro p hp
    exact (secondKernel_hasDerivAt (denominator_pos hτ hp).ne').continuousAt.continuousWithinAt
  · intro p hp
    rw [interior_Ioi] at hp
    rw [(secondKernel_hasDerivAt (denominator_pos hτ hp).ne').deriv]
    have hp1 : 1 < p := hτ.trans_lt hp
    have hfactor : 0 < 5 * (p ^ 2 - 1) - 4 * p * (p - τ) := by
      rw [show 5 * (p ^ 2 - 1) - 4 * p * (p - τ) =
        (p + 5) * (p - 1) + 4 * p * (τ - 1) by ring]
      have h1 := mul_pos (show 0 < p + 5 by linarith) (sub_pos.2 hp1)
      have h2 := mul_nonneg (show 0 ≤ 4 * p by linarith) (sub_nonneg.2 hτ)
      exact add_pos_of_pos_of_nonneg h1 h2
    exact div_pos (mul_pos (pow_pos (sub_pos.2 hp) _) hfactor)
      (pow_pos (denominator_pos hτ hp) _)

/-- The expected gain increases strictly with the sum of the ray coordinates
where the ray activates. -/
theorem activeGain_strictMonoOn {s τ : ℝ} (hs : 0 < s) (hs' : s < 1) (hτ : 1 ≤ τ) :
    StrictMonoOn (activeGain s τ) (Ioi τ) := by
  intro x hx y hy hxy
  change τ < x at hx
  change τ < y at hy
  have hq : 0 < 1 - s := sub_pos.2 hs'
  have hxpos : 0 < x := by linarith
  have hypos : 0 < y := by linarith
  have hxt := sub_pos.2 hx
  have hyt := sub_pos.2 hy
  have hd := denominator_pos hτ hx
  have hsecond : 0 ≤ secondKernel τ x := by unfold secondKernel; positivity
  have hcoef :
      s * (1 - s) / 15 * x + (1 - s) ^ 2 / 90 * (x - τ) ≤
        s * (1 - s) / 15 * y + (1 - s) ^ 2 / 90 * (y - τ) := by
    exact add_le_add
      (mul_le_mul_of_nonneg_left hxy.le (by positivity))
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy.le τ) (by positivity))
  have hprod := mul_le_mul hcoef (secondKernel_strictMonoOn hτ hx hy hxy).le hsecond
    (show 0 ≤ s * (1 - s) / 15 * y + (1 - s) ^ 2 / 90 * (y - τ) by positivity)
  unfold activeGain
  exact mul_lt_mul_of_pos_left
    (add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left (firstKernel_strictMonoOn hτ hx hy hxy) (by positivity)) hprod)
    (by positivity)

private theorem activeGain_pos {s τ p : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hτ : 1 ≤ τ) (hp : τ < p) :
    0 < activeGain s τ p := by
  have hq := sub_pos.2 hs'
  have hd := denominator_pos hτ hp
  have hc := sub_pos.2 hp
  have hp' : 0 < p := by linarith
  unfold activeGain firstKernel secondKernel
  positivity

private theorem rayCoordinates_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hunit : a ^ 2 + b ^ 2 = 1) : a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 := by
  constructor
  · exact ⟨ha, by nlinarith [sq_nonneg b, sq_nonneg (a - 1)]⟩
  · exact ⟨hb, by nlinarith [sq_nonneg a, sq_nonneg (b - 1)]⟩

theorem expectedRayGain_eq_activeGain {s τ a b : ℝ} (hτ : 1 ≤ τ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hunit : a ^ 2 + b ^ 2 = 1) (hp : τ < a + b) :
    expectedRayGain s τ a b = activeGain s τ (a + b) := by
  obtain ⟨ha', hb'⟩ := rayCoordinates_mem ha hb hunit
  rw [expectedRayGain_formula hτ ha' hb', activeGain, firstKernel, secondKernel]
  rw [max_eq_right (sub_nonneg.2 hp.le)]
  rw [show (a + b) ^ 2 - 1 = 2 * (a * b) by nlinarith]
  have hne := (denominator_pos hτ hp).ne'
  rw [show (a + b) ^ 2 - 1 = 2 * (a * b) by nlinarith] at hne
  field_simp
  ring

/-- Every non-diagonal unit ray in the closed positive quadrant has strictly
lower expected gain than the diagonal for `1 ≤ τ < √2`. -/
theorem expectedRayGain_lt_diagonal {s τ a b : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hτ : 1 ≤ τ) (hτ' : τ < Real.sqrt 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hunit : a ^ 2 + b ^ 2 = 1) (hne : a ≠ b) :
    expectedRayGain s τ a b <
      expectedRayGain s τ (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) := by
  have hr := Real.sqrt_nonneg 2
  have hr2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hdiag_unit : (Real.sqrt 2 / 2) ^ 2 + (Real.sqrt 2 / 2) ^ 2 = 1 := by nlinarith
  have hdiag_pos : 0 ≤ Real.sqrt 2 / 2 := by positivity
  have hdiag_sum : Real.sqrt 2 / 2 + Real.sqrt 2 / 2 = Real.sqrt 2 := by ring
  have hdiag_active : τ < Real.sqrt 2 / 2 + Real.sqrt 2 / 2 := by rwa [hdiag_sum]
  rw [expectedRayGain_eq_activeGain hτ hdiag_pos hdiag_pos hdiag_unit hdiag_active, hdiag_sum]
  by_cases hp : τ < a + b
  · rw [expectedRayGain_eq_activeGain hτ ha hb hunit hp]
    have habsq : (a + b) ^ 2 < (Real.sqrt 2) ^ 2 := by
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
    have hab : a + b < Real.sqrt 2 := lt_of_pow_lt_pow_left₀ 2 hr habsq
    exact activeGain_strictMonoOn hs hs' hτ hp hτ' hab
  · obtain ⟨ha', hb'⟩ := rayCoordinates_mem ha hb hunit
    rw [expectedRayGain_formula hτ ha' hb']
    rw [max_eq_left (sub_nonpos.2 (le_of_not_gt hp))]
    simpa using activeGain_pos hs hs' hτ hτ'


private theorem differenceExpectation_reflect (s : ℝ) (f : ℝ → ℝ) :
    differenceExpectation s (fun x => f (-x)) = differenceExpectation s f := by
  simp [differenceExpectation, add_right_comm]

/-- The expectation is invariant under the sign of each ray coordinate. -/
theorem expectedRayGain_eq_abs (s τ a b : ℝ) :
    expectedRayGain s τ a b = expectedRayGain s τ |a| |b| := by
  have hfirst (a b : ℝ) :
      expectedRayGain s τ (-a) b = expectedRayGain s τ a b := by
    have h (x y : ℝ) : rayGain τ (-a) b x y = rayGain τ a b (-x) y := by
      simp [rayGain, neg_mul, mul_neg]
    unfold expectedRayGain
    simp_rw [h]
    exact differenceExpectation_reflect s (fun x => differenceExpectation s (fun y => rayGain τ a b x y))
  have hsecond (a b : ℝ) :
      expectedRayGain s τ a (-b) = expectedRayGain s τ a b := by
    have h (x y : ℝ) : rayGain τ a (-b) x y = rayGain τ a b x (-y) := by
      simp [rayGain, neg_mul, mul_neg]
    unfold expectedRayGain
    simp_rw [h, differenceExpectation_reflect]
  calc
    _ = expectedRayGain s τ |a| b := by
      by_cases ha : 0 ≤ a
      · rw [abs_of_nonneg ha]
      · rw [abs_of_neg (lt_of_not_ge ha), hfirst]
    _ = _ := by
      by_cases hb : 0 ≤ b
      · rw [abs_of_nonneg hb]
      · rw [abs_of_neg (lt_of_not_ge hb), hsecond]

/-- Among all unit rays, the expected gain is maximized exactly at the four
signed diagonals when `1 ≤ τ < √2` and `0 < s < 1`. -/
theorem expectedRayGain_optimal_unit {s τ a b : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hτ : 1 ≤ τ) (hτ' : τ < Real.sqrt 2)
    (hunit : a ^ 2 + b ^ 2 = 1) :
    let best := expectedRayGain s τ (Real.sqrt 2 / 2) (Real.sqrt 2 / 2)
    expectedRayGain s τ a b ≤ best ∧
      (expectedRayGain s τ a b = best ↔ |a| = |b|) := by
  dsimp
  rw [expectedRayGain_eq_abs]
  have habs_unit : |a| ^ 2 + |b| ^ 2 = 1 := by simpa only [sq_abs] using hunit
  by_cases heq : |a| = |b|
  · have hr_sq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hr_nonneg := Real.sqrt_nonneg 2
    have ha_nonneg := abs_nonneg a
    have ha_sq : |a| ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
      rw [← heq] at habs_unit
      nlinarith
    have ha : |a| = Real.sqrt 2 / 2 := by
      have hnonneg : 0 ≤ Real.sqrt 2 / 2 := by positivity
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 ha_sq with h | h
      · exact h
      · linarith
    have hb : |b| = Real.sqrt 2 / 2 := heq.symm.trans ha
    simp [ha, hb]
  · have hlt := expectedRayGain_lt_diagonal hs hs' hτ hτ'
      (abs_nonneg a) (abs_nonneg b) habs_unit heq
    exact ⟨hlt.le, iff_of_false hlt.ne heq⟩

end

end MAIS.Planar

#print axioms MAIS.Planar.coefficientGain_max
#print axioms MAIS.Planar.rayGain_max
#print axioms MAIS.Planar.rayGain_zero_of_nonpos_coordinate
#print axioms MAIS.Planar.differenceExpectation_eq_sparsePair
#print axioms MAIS.Planar.expectedRayGain_eq_sparseCoordinates
#print axioms MAIS.Planar.expectedRayGain_eq_cornerGain
#print axioms MAIS.Planar.cornerGain_formula
#print axioms MAIS.Planar.expectedRayGain_formula
#print axioms MAIS.Planar.activeGain_strictMonoOn
#print axioms MAIS.Planar.expectedRayGain_eq_activeGain
#print axioms MAIS.Planar.expectedRayGain_lt_diagonal
#print axioms MAIS.Planar.expectedRayGain_eq_abs
#print axioms MAIS.Planar.expectedRayGain_optimal_unit

