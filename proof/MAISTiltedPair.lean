module

public import MAISClipping

@[expose] public section

/-!
# The tilted pair for MAIS O48(1)

The positive encoder row `(1,e)` and centered affine decoder improve on the
aligned pair loss under the independent sparse-uniform law.
-/

open MeasureTheory Set
open scoped Interval

namespace MAIS

noncomputable section

/-- First decoder preactivation, with hidden activation `h`. -/
def tiltedFirst (s e h : ℝ) : ℝ :=
  (h - (1 - s) / 2 * (1 + e)) / (1 + e ^ 2) + (1 - s) / 2

/-- Second decoder preactivation, with hidden activation `h`. -/
def tiltedSecond (s e h : ℝ) : ℝ :=
  e * (h - (1 - s) / 2 * (1 + e)) / (1 + e ^ 2) + (1 - s) / 2

/-- Squared error of the untied, two-layer ReLU pair. -/
def tiltedLoss (s e x y : ℝ) : ℝ :=
  (x - relu (tiltedFirst s e (relu (x + e * y)))) ^ 2 +
    (y - relu (tiltedSecond s e (relu (x + e * y)))) ^ 2

/-- Squared error before applying the decoder ReLU on nonnegative inputs. -/
def tiltedAffineLoss (s e x y : ℝ) : ℝ :=
  (x - tiltedFirst s e (x + e * y)) ^ 2 +
    (y - tiltedSecond s e (x + e * y)) ^ 2

private theorem integral_quadratic_unit (A B C : ℝ) :
    (∫ x in (0 : ℝ)..1, A * x ^ 2 + B * x + C) = A / 3 + B / 2 + C := by
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num [smul_eq_mul]
  ring

private theorem integral_affine_square_unit (a b : ℝ) :
    (∫ x in (0 : ℝ)..1, (a * x + b) ^ 2) = a ^ 2 / 3 + a * b + b ^ 2 := by
  calc
    _ = ∫ x in (0 : ℝ)..1, a ^ 2 * x ^ 2 + (2 * a * b) * x + b ^ 2 := by
      congr 1
      funext x
      ring
    _ = _ := by rw [integral_quadratic_unit]; ring

private theorem contrast_square_expectation (s e : ℝ) :
    pairExpectation s (fun x y => (y - e * x + (1 - s) / 2 * (e - 1)) ^ 2) =
      (1 + e ^ 2) * variance s := by
  let c := (1 - s) / 2 * (e - 1)
  have hx : (∫ x in (0 : ℝ)..1, (0 - e * x + c) ^ 2) =
      (-e) ^ 2 / 3 + (-e) * c + c ^ 2 := by
    simpa only [zero_sub, neg_mul] using integral_affine_square_unit (-e) c
  have hy (x : ℝ) : (∫ y in (0 : ℝ)..1, (y - e * x + c) ^ 2) =
      1 / 3 + (-e * x + c) + (-e * x + c) ^ 2 := by
    simpa only [one_mul, one_pow, sub_eq_add_neg, neg_mul, add_assoc] using
      integral_affine_square_unit 1 (-e * x + c)
  have hxy : (∫ x in (0 : ℝ)..1, 1 / 3 + (-e * x + c) + (-e * x + c) ^ 2) =
      (-e) ^ 2 / 3 + (-e * (1 + 2 * c)) / 2 + (1 / 3 + c + c ^ 2) := by
    calc
      _ = ∫ x in (0 : ℝ)..1, (-e) ^ 2 * x ^ 2 + (-e * (1 + 2 * c)) * x +
          (1 / 3 + c + c ^ 2) := by
        congr 1
        funext x
        ring
      _ = _ := integral_quadratic_unit _ _ _
  change pairExpectation s (fun x y => (y - e * x + c) ^ 2) = _
  unfold pairExpectation
  rw [hx, hy 0]
  simp_rw [hy]
  rw [hxy]
  simp only [mul_zero, zero_add, sub_zero]
  unfold variance
  dsimp [c]
  ring

private theorem tiltedAffineLoss_eq (s e x y : ℝ) :
    tiltedAffineLoss s e x y =
      (1 + e ^ 2)⁻¹ * (y - e * x + (1 - s) / 2 * (e - 1)) ^ 2 := by
  have h : 1 + e ^ 2 ≠ 0 := by positivity
  unfold tiltedAffineLoss tiltedFirst tiltedSecond
  field_simp
  ring

/-- The unclipped centered affine projection has the aligned pair loss. -/
theorem tilted_affine_expectation (s e : ℝ) :
    pairExpectation s (tiltedAffineLoss s e) = variance s := by
  have h : 1 + e ^ 2 ≠ 0 := by positivity
  rw [show tiltedAffineLoss s e =
      (fun x y => (1 + e ^ 2)⁻¹ * (y - e * x + (1 - s) / 2 * (e - 1)) ^ 2) from
    funext fun x => funext fun y => tiltedAffineLoss_eq s e x y]
  calc
    _ = (1 + e ^ 2)⁻¹ *
        pairExpectation s (fun x y => (y - e * x + (1 - s) / 2 * (e - 1)) ^ 2) := by
      simp only [pairExpectation, intervalIntegral.integral_const_mul]
      ring
    _ = _ := by rw [contrast_square_expectation, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

private theorem relu_sq_error_le {x p : ℝ} (hx : 0 ≤ x) :
    (x - relu p) ^ 2 ≤ (x - p) ^ 2 := by
  rcases le_or_gt 0 p with hp | hp
  · simp [relu, max_eq_right hp]
  · rw [relu, max_eq_left hp.le, sub_zero]
    nlinarith [mul_nonneg hx (neg_nonneg.mpr hp.le), sq_nonneg p]

private theorem tiltedLoss_le (s e x y : ℝ) (he : 0 ≤ e) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    tiltedLoss s e x y ≤ tiltedAffineLoss s e x y := by
  have h : relu (x + e * y) = x + e * y := max_eq_right (by positivity)
  unfold tiltedLoss tiltedAffineLoss
  rw [h]
  exact add_le_add (relu_sq_error_le hx) (relu_sq_error_le hy)

/-- First decoder preactivation on the all-zero input. -/
theorem tilted_first_zero (s e : ℝ) :
    tiltedFirst s e 0 = -((1 - s) / 2 * e * (1 - e)) / (1 + e ^ 2) := by
  have h : 1 + e ^ 2 ≠ 0 := by positivity
  unfold tiltedFirst
  field_simp
  ring

private theorem tiltedLoss_zero_le (s e : ℝ) (hs : s ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1) :
    tiltedLoss s e 0 0 ≤ tiltedAffineLoss s e 0 0 - (tiltedFirst s e 0) ^ 2 := by
  have h : tiltedFirst s e 0 ≤ 0 := by
    rw [tilted_first_zero]
    have hq := sub_nonneg.mpr hs
    have hp := sub_nonneg.mpr he'
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have hsecond := relu_sq_error_le (p := tiltedSecond s e 0) (x := 0) le_rfl
  simp only [tiltedLoss, tiltedAffineLoss, mul_zero, add_zero, relu, max_self, max_eq_left h]
  simp only [relu] at hsecond
  nlinarith

private theorem continuous_inner {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ y in (0 : ℝ)..1, f x y) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous (μ := volume) hf isCompact_Icc

private theorem integral_mono_unit {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ g x) :
    (∫ x in (0 : ℝ)..1, f x) ≤ ∫ x in (0 : ℝ)..1, g x :=
  intervalIntegral.integral_mono_on zero_le_one
    (hf.intervalIntegrable (μ := volume) _ _) (hg.intervalIntegrable (μ := volume) _ _) h

/-- Clipping saves at least the first-coordinate error at the all-zero atom,
weighted by that atom's probability `s^2`. -/
theorem tilted_pair_bound (s e : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1) :
    pairExpectation s (tiltedLoss s e) ≤ variance s - s ^ 2 * (tiltedFirst s e 0) ^ 2 := by
  have hc : Continuous (Function.uncurry (tiltedLoss s e)) := by
    unfold Function.uncurry tiltedLoss tiltedFirst tiltedSecond relu
    fun_prop
  have ha : Continuous (Function.uncurry (tiltedAffineLoss s e)) := by
    unfold Function.uncurry tiltedAffineLoss tiltedFirst tiltedSecond
    fun_prop
  have hline (x : ℝ) (hx : 0 ≤ x) :
      (∫ y in (0 : ℝ)..1, tiltedLoss s e x y) ≤
        ∫ y in (0 : ℝ)..1, tiltedAffineLoss s e x y := by
    apply integral_mono_unit
    · have H := hc.comp (by fun_prop : Continuous (fun y : ℝ => (x, y)))
      change Continuous (fun y : ℝ => tiltedLoss s e x y) at H
      exact H
    · have H := ha.comp (by fun_prop : Continuous (fun y : ℝ => (x, y)))
      change Continuous (fun y : ℝ => tiltedAffineLoss s e x y) at H
      exact H
    · exact fun y hy => tiltedLoss_le s e x y he hx hy.1
  have haxis :
      (∫ x in (0 : ℝ)..1, tiltedLoss s e x 0) ≤
        ∫ x in (0 : ℝ)..1, tiltedAffineLoss s e x 0 := by
    apply integral_mono_unit
    · have H := hc.comp (by fun_prop : Continuous (fun x : ℝ => (x, (0 : ℝ))))
      change Continuous (fun x : ℝ => tiltedLoss s e x 0) at H
      exact H
    · have H := ha.comp (by fun_prop : Continuous (fun x : ℝ => (x, (0 : ℝ))))
      change Continuous (fun x : ℝ => tiltedAffineLoss s e x 0) at H
      exact H
    · exact fun x hx => tiltedLoss_le s e x 0 he hx.1 le_rfl
  have hdouble : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, tiltedLoss s e x y) ≤
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, tiltedAffineLoss s e x y :=
    integral_mono_unit (continuous_inner hc) (continuous_inner ha) (fun x hx => hline x hx.1)
  have hatom := mul_le_mul_of_nonneg_left (tiltedLoss_zero_le s e hs' he he') (sq_nonneg s)
  have haxes := mul_le_mul_of_nonneg_left (add_le_add haxis (hline 0 le_rfl))
    (mul_nonneg hs (sub_nonneg.mpr hs'))
  have hsquare := mul_le_mul_of_nonneg_left hdouble (sq_nonneg (1 - s))
  rw [← tilted_affine_expectation s e]
  unfold pairExpectation
  linarith [add_le_add (add_le_add hatom haxes) hsquare]

theorem tilted_pair_strict (s e : ℝ) (hs : 0 < s) (hs' : s < 1) (he : 0 < e) (he' : e < 1) :
    pairExpectation s (tiltedLoss s e) < variance s := by
  have h : tiltedFirst s e 0 < 0 := by
    rw [tilted_first_zero]
    have hq := sub_pos.mpr hs'
    have hp := sub_pos.mpr he'
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  exact (tilted_pair_bound s e hs.le hs'.le he.le he'.le).trans_lt
    (sub_lt_self _ (mul_pos (pow_pos hs _) (sq_pos_of_ne_zero (ne_of_lt h))))

/-- The squared alignment of the positive row `(1,e)` for `0 ≤ e ≤ 1`. -/
theorem tilted_row_alignment (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) :
    max (1 : ℝ) (e ^ 2) / (1 + e ^ 2) = 1 / (1 + e ^ 2) := by
  have h : e ^ 2 ≤ 1 := by nlinarith [mul_nonneg he (sub_nonneg.mpr he')]
  rw [max_eq_left h]

/-- For every positive alignment budget at interior sparsity, a positive
encoder tilt has loss strictly below the fully aligned pair cost. -/
theorem tilted_pair_witness (s δ : ℝ) (hs : 0 < s) (hs' : s < 1) (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ 1 - δ ≤ 1 / (1 + e ^ 2) ∧
      pairExpectation s (tiltedLoss s e) < variance s := by
  let e := min (1 / 2 : ℝ) (δ / 2)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he' : e < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have heδ : e ≤ δ := (min_le_right _ _).trans (by linarith)
  have hsq : e ^ 2 ≤ δ := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he'.le)]
  refine ⟨e, he, he', (le_div_iff₀ (by positivity)).2 ?_, tilted_pair_strict s e hs hs' he he'⟩
  nlinarith [mul_nonneg hδ.le (sq_nonneg e)]

#print axioms tilted_affine_expectation
#print axioms tilted_first_zero
#print axioms tilted_pair_bound
#print axioms tilted_row_alignment
#print axioms tilted_pair_witness

end

end MAIS
