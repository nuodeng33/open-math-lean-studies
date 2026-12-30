module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A dimension-dependent upper bound for the volume of a Euclidean ball. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank.Tile

open MeasureTheory Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- Majorize the indicator of a ball by an integrable Gaussian. -/
private theorem ball_le_gaussian (hd : finrank ℝ E = n) {r b : ℝ} (hb : 0 < b)
    (h : ∀ x ∈ Metric.closedBall (0 : E) r, b * ‖x‖ ^ 2 ≤ (n : ℝ)) :
    volume.real (Metric.closedBall (0 : E) r) ≤
      (Real.exp 1 * Real.sqrt (Real.pi / b)) ^ n := by
  let f : E → ℝ := fun x => Real.exp (-b * ‖x‖ ^ 2)
  have hi : (∫ x : E, f x) = Real.sqrt (Real.pi / b) ^ n := by
    unfold f
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, hd, Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast (by positivity : 0 ≤ Real.pi / b)]
    congr 1
    ring
  have hf : Integrable f := Integrable.of_integral_ne_zero (by rw [hi]; positivity)
  have hl : Real.exp (-(n : ℝ)) * volume.real (Metric.closedBall (0 : E) r) ≤
      ∫ x : E, f x := by
    refine (setIntegral_ge_of_const_le_real (f := f) measurableSet_closedBall
      measure_closedBall_lt_top.ne ?_ hf.integrableOn).trans
        (setIntegral_le_integral hf (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le))
    intro x hx
    exact Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg (h x hx))
  rw [hi, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hl
  rwa [mul_pow, ← Real.exp_natCast_mul, mul_one]

/-- The estimate is valid also in dimension zero. -/
theorem volume_closedBall_mul_sqrt_le (hd : finrank ℝ E = n) {R : ℝ} (hR : 0 < R) :
    volume.real (Metric.closedBall (0 : E) R) * (Real.sqrt n) ^ n ≤ (6 * R) ^ n := by
  by_cases hn : n = 0
  · subst hn
    have : Subsingleton E := Module.finrank_zero_iff.mp hd
    have h := ball_le_gaussian hd (r := R) (b := 1) one_pos
      (by intro x _; simp [Subsingleton.elim x (0 : E)])
    simpa only [pow_zero, mul_one] using h
  have hn' : 0 < (n : ℝ) := by positivity
  have hb : 0 < (n : ℝ) / R ^ 2 := by positivity
  have h := ball_le_gaussian hd (r := R) hb (by
    intro x hx
    calc
      _ ≤ (n : ℝ) / R ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hx) 2) hb.le
      _ = _ := div_mul_cancel₀ _ (by positivity))
  have hs : Real.sqrt Real.pi ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by norm_num; exact Real.pi_lt_four.le⟩
  apply (mul_le_mul_of_nonneg_right h (pow_nonneg (Real.sqrt_nonneg _) n)).trans
  rw [← mul_pow, Real.sqrt_div Real.pi_pos.le, Real.sqrt_div hn'.le,
    Real.sqrt_sq hR.le]
  apply pow_le_pow_left₀ (by positivity)
  have hn'' := Real.sqrt_pos.mpr hn'
  calc
    _ = (Real.exp 1 * Real.sqrt Real.pi) * R := by field_simp
    _ ≤ (3 * 2) * R := mul_le_mul_of_nonneg_right
      (mul_le_mul Real.exp_one_lt_three.le hs (Real.sqrt_nonneg _) (by norm_num)) hR.le
    _ = _ := by ring

end LogRank.Tile

