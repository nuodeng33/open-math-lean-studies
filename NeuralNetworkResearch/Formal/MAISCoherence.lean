import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Quantitative estimates for the MAIS O44(1) coherence separation

The frame estimates apply to actual triples of planar vectors. The loss
theorems take inequalities from the sparse-uniform sublevel argument as
hypotheses. The pair-cost formula is proved as an iterated real integral.
-/

open MeasureTheory Set
open scoped Interval

namespace MAIS.Coherence

noncomputable section

abbrev Plane := ℝ × ℝ

def dot (u v : Plane) : ℝ := u.1 * v.1 + u.2 * v.2

def normSq (u : Plane) : ℝ := dot u u

def frameTrace (u v w : Plane) : ℝ := normSq u + normSq v + normSq w

def frameDiff (u v w : Plane) : ℝ :=
  (u.1 ^ 2 + v.1 ^ 2 + w.1 ^ 2 - (u.2 ^ 2 + v.2 ^ 2 + w.2 ^ 2)) / 2

def frameCross (u v w : Plane) : ℝ := u.1 * u.2 + v.1 * v.2 + w.1 * w.2

/-- The two orientations of each of the three unordered pairs. -/
def orderedPairs (a b c : ℝ) : ℝ := a + a + b + b + c + c

def frameEnergy (u v w : Plane) : ℝ :=
  (1 - normSq u) ^ 2 + (1 - normSq v) ^ 2 + (1 - normSq w) ^ 2 +
    orderedPairs (dot u v ^ 2) (dot u w ^ 2) (dot v w ^ 2) / 2

/-- The half squared Frobenius norm of the centered two-dimensional frame
matrix is the sum of the squares of its diagonal and off-diagonal entries. -/
theorem frame_energy_sos (u v w : Plane) :
    frameEnergy u v w - 3 / 5 =
      (5 / 12) * (frameTrace u v w - 12 / 5) ^ 2 +
      ((normSq u - frameTrace u v w / 3) ^ 2 +
        (normSq v - frameTrace u v w / 3) ^ 2 +
        (normSq w - frameTrace u v w / 3) ^ 2) / 2 +
      frameDiff u v w ^ 2 + frameCross u v w ^ 2 := by
  unfold frameEnergy orderedPairs frameTrace frameDiff frameCross normSq dot
  ring

/-- The sum of the six ordered squared inner products for three unit
directions in dimension two. -/
theorem unit_directions_ordered_squares (u v w : Plane)
    (hu : normSq u = 1) (hv : normSq v = 1) (hw : normSq w = 1) :
    3 / 2 ≤ orderedPairs (dot u v ^ 2) (dot u w ^ 2) (dot v w ^ 2) := by
  have h :
      orderedPairs (dot u v ^ 2) (dot u w ^ 2) (dot v w ^ 2) =
        frameTrace u v w ^ 2 / 2 - normSq u ^ 2 - normSq v ^ 2 - normSq w ^ 2 +
          2 * frameDiff u v w ^ 2 + 2 * frameCross u v w ^ 2 := by
    unfold orderedPairs frameTrace frameDiff frameCross normSq dot
    ring
  rw [h, frameTrace, hu, hv, hw]
  nlinarith [sq_nonneg (frameDiff u v w), sq_nonneg (frameCross u v w)]

private theorem frame_row_identity (u v w : Plane) :
    dot u v ^ 2 + dot u w ^ 2 =
      normSq u * (frameTrace u v w / 2 - normSq u) +
      frameDiff u v w * (u.1 ^ 2 - u.2 ^ 2) +
      frameCross u v w * (2 * u.1 * u.2) := by
  unfold frameTrace frameDiff frameCross normSq dot
  ring

private theorem frame_centered_quadratic_bound (u : Plane) (a b : ℝ)
    (h : a ^ 2 + b ^ 2 ≤ (1 / 1000 : ℝ) ^ 2) :
    |a * (u.1 ^ 2 - u.2 ^ 2) + b * (2 * u.1 * u.2)| ≤ normSq u / 1000 := by
  have hnorm : 0 ≤ normSq u := by unfold normSq dot; nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  have hsquares :
      (a * (u.1 ^ 2 - u.2 ^ 2) + b * (2 * u.1 * u.2)) ^ 2 ≤
        (a ^ 2 + b ^ 2) * normSq u ^ 2 := by
    have hIdentity :
        (a ^ 2 + b ^ 2) * normSq u ^ 2 -
          (a * (u.1 ^ 2 - u.2 ^ 2) + b * (2 * u.1 * u.2)) ^ 2 =
        (a * (2 * u.1 * u.2) - b * (u.1 ^ 2 - u.2 ^ 2)) ^ 2 := by
      unfold normSq dot
      ring
    linarith [sq_nonneg (a * (2 * u.1 * u.2) - b * (u.1 ^ 2 - u.2 ^ 2))]
  have hscaled := mul_le_mul_of_nonneg_right h (sq_nonneg (normSq u))
  have htarget :
      (a * (u.1 ^ 2 - u.2 ^ 2) + b * (2 * u.1 * u.2)) ^ 2 ≤ (normSq u / 1000) ^ 2 := by
    nlinarith only [hsquares, hscaled]
  exact abs_le_of_sq_le_sq htarget (by positivity)

private theorem normSq_near (u v w : Plane)
    (h : frameEnergy u v w ≤ 3 / 5 + 1 / 50000000000) :
    |frameTrace u v w - 12 / 5| < 1 / 1000 ∧
    |normSq u - 4 / 5| < 1 / 1000 ∧
    frameDiff u v w ^ 2 + frameCross u v w ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
  have hsos := frame_energy_sos u v w
  have ht : |frameTrace u v w - 12 / 5| < 1 / 10000 := by
    have htSq : (frameTrace u v w - 12 / 5) ^ 2 < (1 / 10000 : ℝ) ^ 2 := by
      linarith [sq_nonneg (normSq u - frameTrace u v w / 3),
        sq_nonneg (normSq v - frameTrace u v w / 3),
        sq_nonneg (normSq w - frameTrace u v w / 3),
        sq_nonneg (frameDiff u v w), sq_nonneg (frameCross u v w)]
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hu : |normSq u - frameTrace u v w / 3| < 1 / 10000 := by
    have huSq : (normSq u - frameTrace u v w / 3) ^ 2 < (1 / 10000 : ℝ) ^ 2 := by
      linarith [sq_nonneg (frameTrace u v w - 12 / 5),
        sq_nonneg (normSq v - frameTrace u v w / 3),
        sq_nonneg (normSq w - frameTrace u v w / 3),
        sq_nonneg (frameDiff u v w), sq_nonneg (frameCross u v w)]
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  refine ⟨lt_trans ht (by norm_num), ?_, ?_⟩
  · obtain ⟨htl, htu⟩ := abs_lt.mp ht
    obtain ⟨hul, huu⟩ := abs_lt.mp hu
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · linarith [sq_nonneg (frameTrace u v w - 12 / 5),
      sq_nonneg (normSq u - frameTrace u v w / 3),
      sq_nonneg (normSq v - frameTrace u v w / 3),
      sq_nonneg (normSq w - frameTrace u v w / 3)]

private theorem frameEnergy_cycle (u v w : Plane) :
    frameEnergy v w u = frameEnergy u v w := by
  unfold frameEnergy orderedPairs normSq dot
  ring

private theorem row_bounded (u v w : Plane)
    (h : frameEnergy u v w ≤ 3 / 5 + 1 / 50000000000) :
    316 / 1000 < dot u v ^ 2 + dot u w ^ 2 ∧
      dot u v ^ 2 + dot u w ^ 2 < 324 / 1000 := by
  obtain ⟨ht, hu, hm⟩ := normSq_near u v w h
  have ⟨htl, htu⟩ := abs_lt.mp ht
  have ⟨hul, huu⟩ := abs_lt.mp hu
  have hlow : 799 / 1000 < normSq u := by linarith
  have hhigh : normSq u < 801 / 1000 := by linarith
  have hdLow : 797 / 2000 < frameTrace u v w / 2 - normSq u := by linarith
  have hdHigh : frameTrace u v w / 2 - normSq u < 803 / 2000 := by linarith
  have hlo := mul_lt_mul' hlow.le hdLow (by norm_num) (by linarith : 0 < normSq u)
  have hhi := mul_lt_mul' hhigh.le hdHigh (by linarith) (by norm_num : 0 < (801 / 1000 : ℝ))
  have ⟨heLow, heHigh⟩ := abs_le.mp
    (frame_centered_quadratic_bound u (frameDiff u v w) (frameCross u v w) hm)
  rw [frame_row_identity]
  constructor <;> linarith

def pairCap (cap : ℝ) (u v : Plane) : Prop :=
  |dot u v| ≤ cap * Real.sqrt (normSq u * normSq v)

/-- A three-column planar frame in the regularized energy sublevel has three
positive column lengths strictly below one and all three coherences at most 11/20. -/
theorem regularized_frame_cap (u v w : Plane)
    (h : frameEnergy u v w ≤ 3 / 5 + 1 / 50000000000) :
    |normSq u - 4 / 5| < 1 / 1000 ∧ |normSq v - 4 / 5| < 1 / 1000 ∧
    |normSq w - 4 / 5| < 1 / 1000 ∧
    pairCap (11 / 20) u v ∧ pairCap (11 / 20) v w ∧ pairCap (11 / 20) w u := by
  have hv : frameEnergy v w u ≤ 3 / 5 + 1 / 50000000000 := by rwa [frameEnergy_cycle]
  have hw : frameEnergy w u v ≤ 3 / 5 + 1 / 50000000000 := by rwa [frameEnergy_cycle, frameEnergy_cycle]
  have huNorm := (normSq_near u v w h).2.1
  have hvNorm := (normSq_near v w u hv).2.1
  have hwNorm := (normSq_near w u v hw).2.1
  have dot_comm (x y : Plane) : dot x y = dot y x := by unfold dot; ring
  have hpair (x y z : Plane)
      (hx : |normSq x - 4 / 5| < 1 / 1000) (hy : |normSq y - 4 / 5| < 1 / 1000)
      (hxRow : dot x y ^ 2 + dot x z ^ 2 < 324 / 1000)
      (hyRow : dot y z ^ 2 + dot y x ^ 2 < 324 / 1000)
      (hzRow : 316 / 1000 < dot z x ^ 2 + dot z y ^ 2) :
      pairCap (11 / 20) x y := by
    rw [dot_comm y x] at hyRow
    rw [dot_comm z x, dot_comm z y] at hzRow
    have hdot : dot x y ^ 2 < 166 / 1000 := by linarith
    have hxLow : 799 / 1000 < normSq x := by linarith [(abs_lt.mp hx).1]
    have hyLow : 799 / 1000 < normSq y := by linarith [(abs_lt.mp hy).1]
    have hprod := mul_lt_mul' hxLow.le hyLow (by norm_num) (by linarith : 0 < normSq x)
    have hroot := Real.sq_sqrt (show 0 ≤ normSq x * normSq y by linarith)
    have hrootNonneg := Real.sqrt_nonneg (normSq x * normSq y)
    unfold pairCap
    apply abs_le.mpr
    constructor <;> nlinarith
  have huRow := row_bounded u v w h
  have hvRow := row_bounded v w u hv
  have hwRow := row_bounded w u v hw
  exact ⟨huNorm, hvNorm, hwNorm, hpair u v w huNorm hvNorm huRow.2 hvRow.2 hwRow.1,
    hpair v w u hvNorm hwNorm hvRow.2 hwRow.2 huRow.1,
    hpair w u v hwNorm huNorm hwRow.2 huRow.2 hvRow.1⟩

def pairCost (d : ℝ) : ℝ := d ^ 2 / 3 - d ^ 3 / 6

private theorem integral_min_sq (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ x in (0 : ℝ)..1, min x a ^ 2) = a ^ 2 - 2 * a ^ 3 / 3 := by
  have hc : Continuous (fun x : ℝ => min x a ^ 2) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 a) (hc.intervalIntegrable (μ := volume) a 1)]
  have h1 : (∫ x in (0 : ℝ)..a, min x a ^ 2) = ∫ x in (0 : ℝ)..a, x ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    exact fun x hx => by dsimp; rw [min_eq_left hx.2]
  have h2 : (∫ x in a..(1 : ℝ), min x a ^ 2) = ∫ _x in a..(1 : ℝ), a ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha1]
    exact fun x hx => by dsimp; rw [min_eq_right hx.1]
  rw [h1, h2, integral_pow, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- The comparison pair risk is the mean squared residual of
`max 0 (x - d*y)` on the uniform unit square. -/
theorem pair_cost_integral (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, min x (d * y) ^ 2) = pairCost d := by
  have hform : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, min x (d * y) ^ 2) =
      ∫ y in (0 : ℝ)..1, d ^ 2 * y ^ 2 - (2 * d ^ 3 / 3) * y ^ 3 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro y hy
    change (∫ x in (0 : ℝ)..1, min x (d * y) ^ 2) = d ^ 2 * y ^ 2 - (2 * d ^ 3 / 3) * y ^ 3
    rw [integral_min_sq (d * y) (mul_nonneg hd hy.1)
      (by simpa using mul_le_mul hd1 hy.2 hy.1 (zero_le_one : (0 : ℝ) ≤ 1))]
    ring
  rw [hform, intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, pairCost]
  ring

theorem pair_cost_relu_integral (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (x - max 0 (x - d * y)) ^ 2) = pairCost d := by
  rw [← pair_cost_integral d hd hd1]
  congr 1
  funext y
  congr 1
  funext x
  by_cases h : d * y ≤ x
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_left (le_of_not_ge h), max_eq_left (sub_nonpos.mpr (le_of_not_ge h)), sub_zero]

/-- The two affected rows of the antipodal trial each have conditional
pair risk 1/6, independent of the third feature. -/
theorem antipodal_pair_cost (q : ℝ) :
    q ^ 2 * (2 * (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      (x - max 0 (x - y)) ^ 2)) = q ^ 2 / 3 := by
  have h : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      (x - max 0 (x - y)) ^ 2) = pairCost 1 := by
    simpa using pair_cost_relu_integral 1 zero_le_one le_rfl
  rw [h, pairCost]
  ring


def positive (c : ℝ) : ℝ := max 0 c

def negative (c : ℝ) : ℝ := max 0 (-c)

private theorem split_direction_square (c : ℝ) :
    c ^ 2 = positive c ^ 2 + negative c ^ 2 := by
  rcases le_total 0 c with h | h
  · unfold positive negative
    rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    ring
  · unfold positive negative
    rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
    ring

private theorem negative_le_cap (c : ℝ) (hc : |c| ≤ 3 / 5) :
    0 ≤ negative c ∧ negative c ≤ 3 / 5 :=
  ⟨le_max_left _ _, max_le (by norm_num) (by linarith [(abs_le.mp hc).1])⟩

theorem pair_cost_lower_of_cap (d : ℝ) (hdcap : d ≤ 3 / 5) :
    (7 / 30) * d ^ 2 ≤ pairCost d := by
  unfold pairCost
  nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hdcap)]

private theorem tiny_q_bounds {q : ℝ} (hsmall : q ≤ (1 / 10 ^ 24 : ℝ)) :
    0 ≤ Real.sqrt q ∧ Real.sqrt q ≤ (1 / 10 ^ 12 : ℝ) := by
  exact ⟨Real.sqrt_nonneg q, (Real.sqrt_le_left (by norm_num)).2 (by norm_num at hsmall ⊢; exact hsmall)⟩

/-- The unregularized loss lower bound clears the antipodal trial by
more than 1/61 after division by q². -/
theorem unregularized_numeric_gap (q : ℝ) (hsmall : q ≤ (1 / 10 ^ 24 : ℝ)) :
    1 / 3 + 1 / 61 <
      (1 - q) * ((7 / 30) * (3 / 2 - 15000 * q) - 720 * Real.sqrt q) := by
  have ⟨_, hsqrt⟩ := tiny_q_bounds hsmall
  have hs : 0 < 1 - (1 / 10 ^ 24 : ℝ) := by norm_num
  have hS : 1 - (1 / 10 ^ 24 : ℝ) ≤ 1 - q := by linarith
  have hBracket :
      (7 / 30) * (3 / 2 - 15000 * (1 / 10 ^ 24)) - 720 * (1 / 10 ^ 12) ≤
      (7 / 30) * (3 / 2 - 15000 * q) - 720 * Real.sqrt q := by linarith
  have hmin :
      0 ≤ (7 / 30 : ℝ) * (3 / 2 - 15000 * (1 / 10 ^ 24)) - 720 * (1 / 10 ^ 12) := by norm_num
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul hS hBracket hmin (by linarith))

/-- All three signed inner products count twice in the comparison pair cost.
Their total negative squared mass is at least 3/2 minus the six positive
squared contributions bounded by `(50 * sqrt q)^2`. -/
theorem pair_cost_of_capped_directions (u v w : Plane) (q : ℝ) (hq : 0 ≤ q)
    (hu : normSq u = 1) (hv : normSq v = 1) (hw : normSq w = 1)
    (hcuv : pairCap (3 / 5) u v) (hcuw : pairCap (3 / 5) u w) (hcvw : pairCap (3 / 5) v w)
    (hpuv : positive (dot u v) ≤ 50 * Real.sqrt q)
    (hpuw : positive (dot u w) ≤ 50 * Real.sqrt q)
    (hpvw : positive (dot v w) ≤ 50 * Real.sqrt q) :
    (7 / 30) * (3 / 2 - 15000 * q) ≤ orderedPairs
      (pairCost (negative (dot u v))) (pairCost (negative (dot u w))) (pairCost (negative (dot v w))) := by
  have hsqrt := Real.sqrt_nonneg q
  have hsqrtSq := Real.sq_sqrt hq
  have hpositive (c : ℝ) (hc : positive c ≤ 50 * Real.sqrt q) : positive c ^ 2 ≤ 2500 * q := by
    have hsq := (sq_le_sq₀ (le_max_left (0 : ℝ) c) (by positivity : 0 ≤ 50 * Real.sqrt q)).2 hc
    change positive c ^ 2 ≤ (50 * Real.sqrt q) ^ 2 at hsq
    nlinarith only [hsq, hsqrtSq]
  simp [pairCap, hu, hv, hw] at hcuv hcuw hcvw
  have hnuvCap := (negative_le_cap _ hcuv).2
  have hnuwCap := (negative_le_cap _ hcuw).2
  have hnvwCap := (negative_le_cap _ hcvw).2
  have hsquares := unit_directions_ordered_squares u v w hu hv hw
  unfold orderedPairs at hsquares ⊢
  rw [split_direction_square (dot u v), split_direction_square (dot u w),
    split_direction_square (dot v w)] at hsquares
  linarith [hpositive _ hpuv, hpositive _ hpuw, hpositive _ hpvw,
    pair_cost_lower_of_cap _ hnuvCap, pair_cost_lower_of_cap _ hnuwCap,
    pair_cost_lower_of_cap _ hnvwCap]

/-- The real pair-loss inequality for three unit directions excludes
the unregularized trial sublevel under the coherence cap of 3/5. -/
theorem unregularized_sublevel_exclusion (u v w : Plane) (q L : ℝ)
    (hq : 0 < q) (hsmall : q ≤ (1 / 10 ^ 24 : ℝ))
    (hu : normSq u = 1) (hv : normSq v = 1) (hw : normSq w = 1)
    (hcuv : pairCap (3 / 5) u v) (hcuw : pairCap (3 / 5) u w) (hcvw : pairCap (3 / 5) v w)
    (hpuv : positive (dot u v) ≤ 50 * Real.sqrt q)
    (hpuw : positive (dot u w) ≤ 50 * Real.sqrt q)
    (hpvw : positive (dot v w) ≤ 50 * Real.sqrt q)
    (hpair : (1 - q) * (orderedPairs (pairCost (negative (dot u v)))
      (pairCost (negative (dot u w))) (pairCost (negative (dot v w))) -
      720 * Real.sqrt q) ≤ L / q ^ 2) :
    q ^ 2 / 3 < L := by
  have hJ := pair_cost_of_capped_directions u v w q hq.le hu hv hw hcuv hcuw hcvw hpuv hpuw hpvw
  have hq' : 0 ≤ 1 - q := by linarith
  have hLower := mul_le_mul_of_nonneg_left (sub_le_sub_right hJ (720 * Real.sqrt q)) hq'
  have hGap := (unregularized_numeric_gap q hsmall).trans_le (hLower.trans hpair)
  have hL : 1 / 3 < L / q ^ 2 := by linarith
  have h := (lt_div_iff₀ (sq_pos_of_pos hq)).mp hL
  linarith

/-- Three planar columns with the equilateral trial Gram matrix. -/
theorem equilateral_trial_gram :
    ∃ u v w : Plane, normSq u = 4 / 5 ∧ normSq v = 4 / 5 ∧ normSq w = 4 / 5 ∧
      dot u v = -2 / 5 ∧ dot u w = -2 / 5 ∧ dot v w = -2 / 5 ∧
      orderedPairs (dot u v ^ 2) (dot u w ^ 2) (dot v w ^ 2) = 24 / 25 := by
  let r : ℝ := Real.sqrt (1 / 5)
  let s : ℝ := Real.sqrt (3 / 5)
  have hr : r ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
  have hs : s ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  refine ⟨(2 * r, 0), (-r, s), (-r, -s), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (2 * r) * (2 * r) + 0 * 0 = _
    nlinarith only [hr]
  · change (-r) * (-r) + s * s = _
    nlinarith only [hr, hs]
  · change (-r) * (-r) + (-s) * (-s) = _
    nlinarith only [hr, hs]
  · change (2 * r) * (-r) + 0 * s = _
    nlinarith only [hr]
  · change (2 * r) * (-r) + 0 * (-s) = _
    nlinarith only [hr]
  · change (-r) * (-r) + s * (-s) = _
    nlinarith only [hr, hs]
  · have huv : dot (2 * r, 0) (-r, s) = -2 / 5 := by dsimp [dot]; nlinarith only [hr]
    have huw : dot (2 * r, 0) (-r, -s) = -2 / 5 := by dsimp [dot]; nlinarith only [hr]
    have hvw : dot (-r, s) (-r, -s) = -2 / 5 := by dsimp [dot]; nlinarith only [hr, hs]
    norm_num [orderedPairs, huv, huw, hvw]

/-- The trial singleton estimate, cube error allowance and ordered penalty
give the normalized objective bound used by the regularized witness. -/
theorem equilateral_trial_upper (q L : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (hL : L ≤ q * (1 - q) ^ 2 / 25 + 9 * q ^ 2) :
    3 * (L + (q / 6) * (24 / 25)) / q ≤ 3 / 5 + 27 * q := by
  have hS : (1 - q) ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ (sub_nonneg.mpr hq1) zero_le_one).2 (by linarith)
  have h := mul_le_mul_of_nonneg_left hS hq.le
  apply (div_le_iff₀ hq).2
  linarith

def clip (u : Plane) : Plane :=
  if normSq u ≤ 1 then u else (u.1 / Real.sqrt (normSq u), u.2 / Real.sqrt (normSq u))

theorem clip_normSq (u : Plane) : normSq (clip u) = min (normSq u) 1 := by
  unfold clip
  split_ifs with h
  · rw [min_eq_left h]
  · have hpos : 0 < normSq u := lt_trans zero_lt_one (lt_of_not_ge h)
    rw [min_eq_right (le_of_not_ge h)]
    have hden := Real.sq_sqrt hpos.le
    have hne : Real.sqrt (normSq u) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
    change (u.1 / Real.sqrt (normSq u)) * (u.1 / Real.sqrt (normSq u)) +
      (u.2 / Real.sqrt (normSq u)) * (u.2 / Real.sqrt (normSq u)) = 1
    field_simp
    simpa [normSq, dot, pow_two] using hden.symm

private theorem clip_eq_of_normSq_lt_one (u : Plane) (h : normSq (clip u) < 1) :
    clip u = u := by
  unfold clip
  split_ifs with hu
  · rfl
  · have hEq := clip_normSq u
    rw [min_eq_right (le_of_not_ge hu)] at hEq
    linarith

/-- The quantitative regularized witness, conditional on the upper trial
estimate and the lower estimate from the three singleton risks. -/
theorem regularized_sublevel_witness (u v w : Plane) (q E L : ℝ)
    (hq : 0 < q) (hsmall : q ≤ (1 / 10 ^ 24 : ℝ))
    (hL : L ≤ E) (hupper : 3 * E / q ≤ 3 / 5 + 27 * q)
    (hlower : frameEnergy (clip u) (clip v) (clip w) - 6 * q - 18 * Real.sqrt q ≤ 3 * E / q) :
    L < q / 3 - q ^ 2 / 4 ∧
      0 < normSq u ∧ 0 < normSq v ∧ 0 < normSq w ∧
      pairCap (11 / 20) u v ∧ pairCap (11 / 20) v w ∧ pairCap (11 / 20) w u := by
  have ⟨_, hsqrt⟩ := tiny_q_bounds hsmall
  have hsqrtSq := Real.sq_sqrt hq.le
  have hsmallErrors : 33 * q + 18 * Real.sqrt q ≤ 20 * Real.sqrt q := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg q) (sub_nonneg.mpr hsqrt)]
  have hf : frameEnergy (clip u) (clip v) (clip w) ≤ 3 / 5 + 1 / 50000000000 := by
    linarith
  obtain ⟨hNu, hNv, hNw, huv, hvw, hwu⟩ := regularized_frame_cap (clip u) (clip v) (clip w) hf
  have hUnclipU := clip_eq_of_normSq_lt_one u (by linarith [(abs_lt.mp hNu).2])
  have hUnclipV := clip_eq_of_normSq_lt_one v (by linarith [(abs_lt.mp hNv).2])
  have hUnclipW := clip_eq_of_normSq_lt_one w (by linarith [(abs_lt.mp hNw).2])
  rw [hUnclipU] at hNu
  rw [hUnclipV] at hNv
  rw [hUnclipW] at hNw
  rw [hUnclipU, hUnclipV] at huv
  rw [hUnclipV, hUnclipW] at hvw
  rw [hUnclipW, hUnclipU] at hwu
  have hn : 3 * E / q < 1 - 3 * q / 4 := by linarith
  have hE := (div_lt_iff₀ hq).mp hn
  exact ⟨by nlinarith, by linarith [(abs_lt.mp hNu).1], by linarith [(abs_lt.mp hNv).1],
    by linarith [(abs_lt.mp hNw).1], huv, hvw, hwu⟩

end
end MAIS.Coherence

#print axioms MAIS.Coherence.frame_energy_sos
#print axioms MAIS.Coherence.unit_directions_ordered_squares
#print axioms MAIS.Coherence.regularized_frame_cap
#print axioms MAIS.Coherence.pair_cost_integral
#print axioms MAIS.Coherence.pair_cost_relu_integral
#print axioms MAIS.Coherence.antipodal_pair_cost
#print axioms MAIS.Coherence.equilateral_trial_gram
#print axioms MAIS.Coherence.equilateral_trial_upper
#print axioms MAIS.Coherence.clip_normSq
#print axioms MAIS.Coherence.regularized_sublevel_witness
#print axioms MAIS.Coherence.pair_cost_of_capped_directions
#print axioms MAIS.Coherence.unregularized_numeric_gap
#print axioms MAIS.Coherence.unregularized_sublevel_exclusion
