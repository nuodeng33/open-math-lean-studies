module

public import MAISClipping

@[expose] public section

/-!
# MAIS O51: the negative-cross quadratic branch and local expansion

The branch coefficients are the exact bias-dependent formulas from `PROOF.md`.
The clipping and rational expansion identities correspond to `LOCAL-BOUNDARY.md`.
-/

open MeasureTheory Set
open scoped Interval

namespace MAIS.O51LocalBoundary

noncomputable section

local notation "q(" s ")" => (1 - s)

def mean (s : ℝ) : ℝ := q(s) / 2

/-- The negative-cross directional coefficient after minimizing the slope. -/
def negativeBranch (s z : ℝ) : ℝ :=
  q(s) * variance s + q(s) * (z - mean s) ^ 2 / 4 +
    if z < 0 then 0 else
      if z ≤ 1 then s ^ 2 * z ^ 2 + s * q(s) * z ^ 3 / 3
      else s ^ 2 * z ^ 2 + s * q(s) * (z ^ 2 - z + 1 / 3)

/-- The positive-cross directional coefficient after minimizing the slope. -/
def positiveBranch (s z : ℝ) : ℝ :=
  q(s) * variance s + q(s) * (z - mean s) ^ 2 / 4 +
    if z < 0 then s ^ 2 * z ^ 2 + s * q(s) * (z ^ 2 - z + 1 / 3) else
      if z ≤ 1 then s * q(s) * (1 - z) ^ 3 / 3 else 0

def stationary (s z : ℝ) : ℝ :=
  s * q(s) * z ^ 2 + (q(s) / 2 + 2 * s ^ 2) * z - q(s) ^ 2 / 4

private theorem negativeBranch_of_mem {s z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    negativeBranch s z =
      q(s) * variance s + q(s) * (z - mean s) ^ 2 / 4 +
        (s ^ 2 * z ^ 2 + s * q(s) * z ^ 3 / 3) := by
  simp [negativeBranch, not_lt.mpr hz.1, hz.2]

private theorem positiveBranch_of_mem {s z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    positiveBranch s z =
      q(s) * variance s + q(s) * (z - mean s) ^ 2 / 4 + s * q(s) * (1 - z) ^ 3 / 3 := by
  simp [positiveBranch, not_lt.mpr hz.1, hz.2]

/-- Completing the slope square leaves the stated interior negative branch. -/
theorem slope_completion (s A z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    q(s) * (A ^ 2 / 3 + A * (z - mean s) + z ^ 2 - q(s) * z + q(s) / 3) +
        s ^ 2 * z ^ 2 + s * q(s) * z ^ 3 / 3 =
      negativeBranch s z + q(s) / 3 * (A - 3 * (mean s - z) / 2) ^ 2 := by
  rw [negativeBranch_of_mem hz]
  unfold mean variance
  ring

/-- The stationarity polynomial has a root strictly between zero and the mean. -/
theorem stationary_exists (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    ∃ z ∈ Ioo 0 (mean s), stationary s z = 0 := by
  have hq : 0 < q(s) := sub_pos.mpr hs'
  have hmean : 0 < mean s := by unfold mean; positivity
  have hzero : stationary s 0 < 0 := by
    simp only [stationary, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, zero_sub]
    exact neg_lt_zero.mpr (by positivity)
  have htop : 0 < stationary s (mean s) := by
    have h : stationary s (mean s) = s * q(s) * (mean s) ^ 2 + 2 * s ^ 2 * mean s := by
      unfold stationary mean
      ring
    rw [h]
    positivity
  have hc : Continuous (stationary s) := by unfold stationary; fun_prop
  obtain ⟨z, hz, hroot⟩ := intermediate_value_Icc hmean.le hc.continuousOn
    (show (0 : ℝ) ∈ Icc (stationary s 0) (stationary s (mean s)) from ⟨hzero.le, htop.le⟩)
  refine ⟨z, ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩, hroot⟩
  · rintro rfl
    exact hzero.ne hroot
  · rintro rfl
    exact htop.ne hroot.symm

private theorem negativeBranch_gap {s z z₀ : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)
    (hz₀ : z₀ ∈ Icc (0 : ℝ) 1) :
    negativeBranch s z - negativeBranch s z₀ = stationary s z₀ * (z - z₀) +
      (q(s) / 4 + s ^ 2 + s * q(s) * (z + 2 * z₀) / 3) * (z - z₀) ^ 2 := by
  rw [negativeBranch_of_mem hz, negativeBranch_of_mem hz₀]
  unfold stationary mean
  ring

private theorem negative_strict_of_mem {s z z₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hz : z ∈ Icc (0 : ℝ) 1) (hz₀ : z₀ ∈ Icc (0 : ℝ) 1)
    (hroot : stationary s z₀ = 0) (hne : z ≠ z₀) :
    negativeBranch s z₀ < negativeBranch s z := by
  have hq : 0 < q(s) := sub_pos.mpr hs'
  have hzpos := hz.1
  have hz₀pos := hz₀.1
  have hdiff : 0 < (z - z₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  apply sub_pos.mp
  rw [negativeBranch_gap hz hz₀, hroot, zero_mul, zero_add]
  positivity

/-- The interior stationary point is the unique minimizer over all real biases. -/
theorem negativeBranch_strict_min {s z₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hz₀ : z₀ ∈ Ioo 0 (mean s)) (hroot : stationary s z₀ = 0)
    {z : ℝ} (hne : z ≠ z₀) : negativeBranch s z₀ < negativeBranch s z := by
  have hq : 0 < q(s) := sub_pos.mpr hs'
  have hm : 0 < mean s := by unfold mean; positivity
  have hm' : mean s < 1 := by unfold mean; linarith
  have hz₀' : z₀ ∈ Icc (0 : ℝ) 1 := ⟨hz₀.1.le, (hz₀.2.trans hm').le⟩
  have hlow : negativeBranch s z₀ < negativeBranch s 0 :=
    negative_strict_of_mem hs hs' ⟨le_rfl, zero_le_one⟩ hz₀' hroot (ne_of_lt hz₀.1)
  have hhigh : negativeBranch s z₀ < negativeBranch s 1 :=
    negative_strict_of_mem hs hs' ⟨zero_le_one, le_rfl⟩ hz₀' hroot (ne_of_gt (hz₀.2.trans hm'))
  by_cases hz : z < 0
  · apply hlow.trans_le
    rw [negativeBranch_of_mem ⟨le_rfl, zero_le_one⟩, negativeBranch, ite_eq_left hz]
    have h : 0 ≤ q(s) * (-z * (2 * mean s - z)) := by
      exact mul_nonneg hq.le (mul_nonneg (by linarith) (by linarith))
    nlinarith only [h]
  by_cases hz' : z ≤ 1
  · exact negative_strict_of_mem hs hs' ⟨le_of_not_gt hz, hz'⟩ hz₀' hroot hne
  · apply hhigh.trans_le
    rw [negativeBranch_of_mem ⟨zero_le_one, le_rfl⟩, negativeBranch, ite_eq_right hz, ite_eq_right hz']
    have hz1 : 0 ≤ z - 1 := by linarith [lt_of_not_ge hz']
    have h1 : 0 ≤ q(s) * ((z - 1) * (z + 1 - 2 * mean s)) := by
      exact mul_nonneg hq.le (mul_nonneg hz1 (by linarith))
    have h2 : 0 ≤ s ^ 2 * ((z - 1) * (z + 1)) :=
      mul_nonneg (sq_nonneg s) (mul_nonneg hz1 (by linarith))
    have h3 : 0 ≤ s * q(s) * ((z - 1) * z) := by
      exact mul_nonneg (by positivity) (mul_nonneg hz1 (by linarith))
    nlinarith only [h1, h2, h3]

theorem positiveBranch_value (s : ℝ) :
    positiveBranch s (1 / 2) = q(s) * (4 + 10 * s - 9 * s ^ 2) / 48 := by
  rw [positiveBranch_of_mem (by norm_num)]
  unfold mean variance
  ring

private theorem positive_strict_of_mem {s z : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hz : z ∈ Icc (0 : ℝ) 1) (hne : z ≠ 1 / 2) :
    positiveBranch s (1 / 2) < positiveBranch s z := by
  have hq : 0 < q(s) := sub_pos.mpr hs'
  have hz1 : 0 ≤ 1 - z := sub_nonneg.mpr hz.2
  have hdiff : 0 < (z - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have h : positiveBranch s z - positiveBranch s (1 / 2) =
      (q(s) / 4 + s * q(s) * (2 - z) / 3) * (z - 1 / 2) ^ 2 := by
    rw [positiveBranch_of_mem hz, positiveBranch_of_mem (by norm_num)]
    unfold mean
    ring
  have hz2 : 0 ≤ 2 - z := by linarith
  apply sub_pos.mp
  rw [h]
  positivity

/-- The positive branch has its unique global bias minimum at one half. -/
theorem positiveBranch_strict_min {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {z : ℝ} (hne : z ≠ 1 / 2) : positiveBranch s (1 / 2) < positiveBranch s z := by
  have hq : 0 < q(s) := sub_pos.mpr hs'
  have hm : 0 < mean s := by unfold mean; positivity
  have hm' : mean s < 1 := by unfold mean; linarith
  by_cases hz : z < 0
  · apply (positive_strict_of_mem hs hs' ⟨le_rfl, zero_le_one⟩ (by norm_num)).trans_le
    rw [positiveBranch_of_mem ⟨le_rfl, zero_le_one⟩, positiveBranch, ite_eq_left hz]
    have h1 : 0 ≤ q(s) * (-z * (2 * mean s - z)) := by
      exact mul_nonneg hq.le (mul_nonneg (by linarith) (by linarith))
    have h2 : 0 ≤ s ^ 2 * z ^ 2 := by positivity
    have h3 : 0 ≤ s * q(s) * ((-z) * (1 - z)) := by
      exact mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
    nlinarith only [h1, h2, h3]
  by_cases hz' : z ≤ 1
  · exact positive_strict_of_mem hs hs' ⟨le_of_not_gt hz, hz'⟩ hne
  · apply (positive_strict_of_mem hs hs' ⟨zero_le_one, le_rfl⟩ (by norm_num)).trans_le
    rw [positiveBranch_of_mem ⟨zero_le_one, le_rfl⟩, positiveBranch, ite_eq_right hz, ite_eq_right hz']
    have h : 0 ≤ q(s) * ((z - 1) * (z + 1 - 2 * mean s)) := by
      exact mul_nonneg hq.le (mul_nonneg (by linarith [lt_of_not_ge hz'])
        (by linarith [lt_of_not_ge hz']))
    nlinarith only [h]

/-- For every physical interior sparsity, the negative minimum is strictly smaller. -/
theorem negativeBranch_lt_positiveBranch {s z₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hz₀ : z₀ ∈ Ioo 0 (mean s)) (hroot : stationary s z₀ = 0) (z : ℝ) :
    negativeBranch s z₀ < positiveBranch s z := by
  have hq : 0 < q(s) := sub_pos.mpr hs'
  have hneg (trial : ℝ) : negativeBranch s z₀ ≤ negativeBranch s trial := by
    by_cases h : trial = z₀
    · rw [h]
    · exact (negativeBranch_strict_min hs hs' hz₀ hroot h).le
  have hpos : positiveBranch s (1 / 2) ≤ positiveBranch s z := by
    by_cases h : z = 1 / 2
    · rw [h]
    · exact (positiveBranch_strict_min hs hs' h).le
  apply lt_of_lt_of_le _ hpos
  by_cases hhalf : s ≤ 1 / 2
  · have htrial : (1 / 2 - s : ℝ) ∈ Icc 0 1 := ⟨by linarith, by linarith⟩
    apply lt_of_le_of_lt (hneg _)
    have hgap : positiveBranch s (1 / 2) - negativeBranch s (1 / 2 - s) =
        s ^ 3 * (3 - 2 * s - 4 * s ^ 2) / 12 := by
      rw [positiveBranch_value, negativeBranch_of_mem htrial]
      unfold mean variance
      ring
    have hp : 0 < 3 - 2 * s - 4 * s ^ 2 := by
      nlinarith [mul_nonneg hs.le (show 0 ≤ 1 / 2 - s by linarith)]
    apply sub_pos.mp
    rw [hgap]
    positivity
  · apply lt_of_le_of_lt (hneg 0)
    have hgap : positiveBranch s (1 / 2) - negativeBranch s 0 = q(s) * (8 * s - 3) / 48 := by
      rw [positiveBranch_value, negativeBranch_of_mem ⟨le_rfl, zero_le_one⟩]
      unfold mean variance
      ring
    have hp : 0 < 8 * s - 3 := by linarith [lt_of_not_ge hhalf]
    apply sub_pos.mp
    rw [hgap]
    positivity

/-- Both directional minima, including the strictly winning negative branch. -/
theorem branch_minima (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    ∃ z₀ ∈ Ioo 0 (mean s), stationary s z₀ = 0 ∧
      (∀ z, z ≠ z₀ → negativeBranch s z₀ < negativeBranch s z) ∧
      (∀ z, z ≠ 1 / 2 → positiveBranch s (1 / 2) < positiveBranch s z) ∧
      negativeBranch s z₀ < positiveBranch s (1 / 2) := by
  obtain ⟨z₀, hz₀, hroot⟩ := stationary_exists s hs hs'
  exact ⟨z₀, hz₀, hroot, fun _ => negativeBranch_strict_min hs hs' hz₀ hroot,
    fun _ => positiveBranch_strict_min hs hs', negativeBranch_lt_positiveBranch hs hs' hz₀ hroot _⟩

def moment (s z : ℝ) : ℝ := q(s) * (1 - z) ^ 4 / 4

/-- The exact numerator of the parameter-dependent part of the profiled loss. -/
def localNumerator (s J A z t : ℝ) : ℝ :=
  let a := 1 + t * A
  J * (a ^ 2 - 2 * a + t ^ 2) - q(s) * t * (a + 1) * moment s z / 3

def linearTerm (s J A z : ℝ) : ℝ := 2 * J * A - 2 * q(s) * moment s z / 3

def quadraticTerm (s J A z : ℝ) : ℝ := J * (1 - 2 * A ^ 2) + q(s) * A * moment s z

def cubicTerm (s J A z : ℝ) : ℝ := J * (2 * A ^ 3 - 2 * A) - 4 * q(s) * A ^ 2 * moment s z / 3

/-- The coefficient formulas give a third-order jet with an exact fourth-order remainder. -/
theorem local_jet (s J A z t : ℝ) :
    localNumerator s J A z t =
      (1 + t * A) ^ 2 * (-J + t * linearTerm s J A z +
        t ^ 2 * quadraticTerm s J A z + t ^ 3 * cubicTerm s J A z) +
      t ^ 4 * (J * A ^ 2 * (3 - 2 * A ^ 2) + 5 * A ^ 3 * q(s) * moment s z / 3 +
        t * (2 * J * A ^ 3 * (1 - A ^ 2) + 4 * A ^ 4 * q(s) * moment s z / 3)) := by
  unfold localNumerator linearTerm quadraticTerm cubicTerm
  ring

def criticalImportance (s z : ℝ) : ℝ := 2 * q(s) * moment s z / (9 * (mean s - z))

/-- Along the stationary ray, the cubic energy coefficient changes sign at `J_*`. -/
theorem cubic_energy (s J z : ℝ) (hz : z < mean s) :
    linearTerm s J (3 * (mean s - z) / 2) z = 3 * (mean s - z) * (J - criticalImportance s z) := by
  unfold linearTerm criticalImportance
  have hh : mean s - z ≠ 0 := ne_of_gt (sub_pos.mpr hz)
  field_simp
  ring

private theorem clipping_polynomial (a r : ℝ) (ha : 0 < a) :
    (∫ x in (0 : ℝ)..(r / a), x ^ 2 - ((a - 1) * x - r) ^ 2) =
      -(a + 1) * r ^ 3 / (3 * a ^ 2) := by
  calc
    _ = ∫ x in (0 : ℝ)..(r / a),
        (1 - (a - 1) ^ 2) * x ^ 2 + 2 * (a - 1) * r * x - r ^ 2 := by
      congr 1
      funext x
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_id, intervalIntegral.integral_const]
      simp only [smul_eq_mul, div_pow]
      field_simp [ne_of_gt ha]
      ring

/-- Exact integrated ReLU correction on the uniform part of the first row. -/
theorem clipping_correction (a r : ℝ) (ha : 0 < a) (hr : 0 ≤ r) (hr' : r ≤ a) :
    (∫ x in (0 : ℝ)..1, (x - relu (a * x - r)) ^ 2 - ((a - 1) * x - r) ^ 2) =
      -(a + 1) * r ^ 3 / (3 * a ^ 2) := by
  let b := r / a
  let f : ℝ → ℝ := fun x => (x - relu (a * x - r)) ^ 2 - ((a - 1) * x - r) ^ 2
  have hf : Continuous f := by dsimp [f, relu]; fun_prop
  have hb₀ : 0 ≤ b := div_nonneg hr ha.le
  have hb₁ : b ≤ 1 := (div_le_iff₀ ha).2 (by simpa using hr')
  have hleft : (∫ x in (0 : ℝ)..b, f x) =
      ∫ x in (0 : ℝ)..(r / a), x ^ 2 - ((a - 1) * x - r) ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hb₀]
    intro x hx
    have h : a * x - r ≤ 0 := by
      have hxb : x ≤ r / a := hx.2
      linarith only [(le_div_iff₀ ha).1 hxb]
    simp [f, relu, max_eq_left h]
  have hright : (∫ x in b..(1 : ℝ), f x) = 0 := by
    have heq : (∫ x in b..(1 : ℝ), f x) = ∫ _ in b..(1 : ℝ), (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hb₁]
      intro x hx
      have h : 0 ≤ a * x - r := by
        have hbx : r / a ≤ x := hx.1
        linarith only [(div_le_iff₀ ha).1 hbx]
      simp only [f, relu, max_eq_right h]
      ring
    simp [heq]
  change (∫ x in (0 : ℝ)..1, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ b)
      (hf.intervalIntegrable b _), hleft, hright, add_zero, clipping_polynomial a r ha]

private theorem hinge_moment (n : ℕ) (hn : n ≠ 0) (z : ℝ) :
    (∫ x in (0 : ℝ)..1, relu (z - x) ^ n) =
      (relu z ^ (n + 1) - relu (z - 1) ^ (n + 1)) / (n + 1) := by
  have hsucc : n + 1 ≠ 0 := by omega
  have hc : Continuous (fun x => relu (z - x) ^ n) := by unfold relu; fun_prop
  have eval (b : ℝ) (hb : 0 ≤ b) (hbz : b ≤ z) :
      (∫ x in (0 : ℝ)..b, relu (z - x) ^ n) =
        (z ^ (n + 1) - (z - b) ^ (n + 1)) / (n + 1) := by
    calc
      _ = ∫ x in (0 : ℝ)..b, (z - x) ^ n := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hb]
        intro x hx
        change relu (z - x) ^ n = (z - x) ^ n
        rw [relu, max_eq_right (sub_nonneg.mpr (hx.2.trans hbz))]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ n) z, integral_pow,
          sub_zero]
  have evalZero (b : ℝ) (hb : b ≤ 1) (hbz : z ≤ b) :
      (∫ x in b..(1 : ℝ), relu (z - x) ^ n) = 0 := by
    calc
      _ = ∫ _ in b..(1 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hb]
        intro x hx
        change relu (z - x) ^ n = 0
        rw [relu, max_eq_left (sub_nonpos.mpr (hbz.trans hx.1)), zero_pow hn]
      _ = _ := by simp
  by_cases hz : z ≤ 0
  · rw [evalZero 0 zero_le_one hz]
    simp [relu, max_eq_left hz, max_eq_left (show z - 1 ≤ 0 by linarith), zero_pow hsucc]
  by_cases hz' : z ≤ 1
  · have hz₀ : 0 ≤ z := le_of_not_ge hz
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ z)
      (hc.intervalIntegrable z _), eval z hz₀ le_rfl, evalZero z hz' le_rfl]
    simp [relu, max_eq_right hz₀, max_eq_left (sub_nonpos.mpr hz'), zero_pow hsucc]
  · have hz₁ : 1 ≤ z := le_of_not_ge hz'
    rw [eval 1 zero_le_one hz₁]
    simp [relu, max_eq_right (zero_le_one.trans hz₁), max_eq_right (sub_nonneg.mpr hz₁)]

private theorem hinge_moment_reflected (n : ℕ) (hn : n ≠ 0) (z : ℝ) :
    (∫ x in (0 : ℝ)..1, relu (x - z) ^ n) =
      (relu (1 - z) ^ (n + 1) - relu (-z) ^ (n + 1)) / (n + 1) := by
  calc
    _ = ∫ x in (0 : ℝ)..1, relu ((1 - z) - (1 - x)) ^ n := by
      congr 1
      funext x
      rw [show x - z = 1 - z - (1 - x) by ring]
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => relu ((1 - z) - x) ^ n) 1,
        sub_self, sub_zero, hinge_moment n hn, show 1 - z - 1 = -z by ring]

/-- The negative branch formula is the sparse-uniform squared hinge moment. -/
theorem negativeBranch_expectation (s z : ℝ) :
    negativeBranch s z = q(s) * variance s + q(s) * (z - mean s) ^ 2 / 4 +
      s * (s * relu z ^ 2 + q(s) * ∫ x in (0 : ℝ)..1, relu (z - x) ^ 2) := by
  rw [hinge_moment 2 (by decide)]
  by_cases hz : z < 0
  · simp [negativeBranch, relu, hz, max_eq_left hz.le,
      max_eq_left (show z - 1 ≤ 0 by linarith)]
  by_cases hz' : z ≤ 1
  · simp [negativeBranch, relu, hz, hz', max_eq_right (le_of_not_gt hz)]
    ring
  · have hz₁ : 1 ≤ z := le_of_not_ge hz'
    simp [negativeBranch, relu, hz, hz', max_eq_right (zero_le_one.trans hz₁),
      max_eq_right (sub_nonneg.mpr hz₁)]
    ring

/-- The positive branch formula is the reflected sparse-uniform squared hinge moment. -/
theorem positiveBranch_expectation (s z : ℝ) :
    positiveBranch s z = q(s) * variance s + q(s) * (z - mean s) ^ 2 / 4 +
      s * (s * relu (-z) ^ 2 + q(s) * ∫ x in (0 : ℝ)..1, relu (x - z) ^ 2) := by
  rw [hinge_moment_reflected 2 (by decide)]
  by_cases hz : z < 0
  · simp [positiveBranch, relu, hz, max_eq_right (neg_nonneg.mpr hz.le),
      max_eq_right (show 0 ≤ 1 - z by linarith)]
    ring
  by_cases hz' : z ≤ 1
  · simp [positiveBranch, relu, hz, hz', max_eq_left (neg_nonpos.mpr (le_of_not_gt hz))]
    ring
  · simp [positiveBranch, relu, hz, hz', max_eq_left (neg_nonpos.mpr (le_of_not_gt hz)),
      max_eq_left (sub_nonpos.mpr (le_of_not_ge hz'))]

/-- The negative ray's clipping moment includes the atom at zero. -/
theorem third_moment (s z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    s * relu (-z) ^ 3 + q(s) * (∫ x in (0 : ℝ)..1, relu (x - z) ^ 3) = moment s z := by
  rw [hinge_moment_reflected 3 (by decide)]
  simp [moment, relu, max_eq_left (neg_nonpos.mpr hz.1), max_eq_right (sub_nonneg.mpr hz.2)]
  ring

/-- The degree-13 polynomial printed by the exact O51 boundary checker. -/
def projectedQuartic (s : ℝ) : ℝ :=
  2916 * s ^ 13 + 5832 * s ^ 12 + 5643 * s ^ 11 - 9513 * s ^ 10 + 8001 * s ^ 9 +
    27549 * s ^ 8 - 7809 * s ^ 7 - 12933 * s ^ 6 + 24319 * s ^ 5 + 6071 * s ^ 4 -
    6942 * s ^ 3 + 3002 * s ^ 2 + 1072 * s - 104

private def positivePart (t : ℝ) : ℝ :=
  47104 * t ^ 11 + 245248 * t ^ 10 + 726720 * t ^ 9 + 1429360 * t ^ 8 +
    2032352 * t ^ 7 + 2188628 * t ^ 6 + 1833724 * t ^ 5 + 1228355 * t ^ 4 +
    658690 * t ^ 3 + 263241 * t ^ 2 + 67088 * t + 7754

private theorem projected_reparam {s : ℝ} (hs : s < 1) :
    projectedQuartic s =
      q(s) ^ 13 * ((s / q(s)) ^ 2 * positivePart (s / q(s)) - 280 * (s / q(s)) - 104) := by
  have hq : q(s) ≠ 0 := ne_of_gt (sub_pos.mpr hs)
  unfold projectedQuartic positivePart
  simp only [div_pow]
  field_simp [hq]
  ring

private theorem normalized_monotone {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    positivePart a - 280 / a - 104 / a ^ 2 < positivePart b - 280 / b - 104 / b ^ 2 := by
  have hb := ha.trans hab
  have hp : positivePart a ≤ positivePart b := by
    unfold positivePart
    gcongr
  have h1 : (280 : ℝ) / b < 280 / a := div_lt_div_of_pos_left (by norm_num) ha hab
  have h2 : (104 : ℝ) / b ^ 2 ≤ 104 / a ^ 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr
  linarith

private theorem normalized_zero {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (h : projectedQuartic s = 0) :
    positivePart (s / q(s)) - 280 / (s / q(s)) - 104 / (s / q(s)) ^ 2 = 0 := by
  have hq := sub_pos.mpr hs'
  have ht : 0 < s / q(s) := div_pos hs hq
  rw [projected_reparam hs'] at h
  have hnorm := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (ne_of_gt hq))
  calc
    _ = ((s / q(s)) ^ 2 * positivePart (s / q(s)) - 280 * (s / q(s)) - 104) /
        (s / q(s)) ^ 2 := by
      generalize s / q(s) = t at ht ⊢
      field_simp [ne_of_gt ht]
    _ = 0 := by rw [hnorm, zero_div]

/-- The projected quartic has exactly one physical root, isolated by rational endpoints. -/
theorem projectedQuartic_root :
    ∃ s ∈ Ioo (815684 / 10 ^ 7 : ℝ) (815685 / 10 ^ 7), projectedQuartic s = 0 ∧
      ∀ s' ∈ Ioo (0 : ℝ) 1, projectedQuartic s' = 0 → s' = s := by
  have hlo : projectedQuartic (815684 / 10 ^ 7) < 0 := by norm_num [projectedQuartic]
  have hhi : 0 < projectedQuartic (815685 / 10 ^ 7) := by norm_num [projectedQuartic]
  have hc : Continuous projectedQuartic := by unfold projectedQuartic; fun_prop
  obtain ⟨s, hs, hroot⟩ := intermediate_value_Icc (by norm_num :
      (815684 / 10 ^ 7 : ℝ) ≤ 815685 / 10 ^ 7) hc.continuousOn
    (show (0 : ℝ) ∈ Icc (projectedQuartic (815684 / 10 ^ 7))
      (projectedQuartic (815685 / 10 ^ 7)) from ⟨hlo.le, hhi.le⟩)
  have hs₀ : 0 < s := (by norm_num : (0 : ℝ) < 815684 / 10 ^ 7).trans_le hs.1
  have hs₁ : s < 1 := hs.2.trans_lt (by norm_num)
  have hnormalized := normalized_zero hs₀ hs₁ hroot
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, hroot, ?_⟩
  · rintro rfl
    exact hlo.ne hroot
  · rintro rfl
    exact hhi.ne hroot.symm
  · intro s' hs' hroot'
    have hnormalized' := normalized_zero hs'.1 hs'.2 hroot'
    have hq := sub_pos.mpr hs₁
    have hq' := sub_pos.mpr hs'.2
    have hmono {x y : ℝ} (hx : x < 1) (hy : y < 1) (hxy : x < y) :
        x / q(x) < y / q(y) := by
      apply (div_lt_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy)).2
      nlinarith only [hxy]
    rcases lt_trichotomy s' s with h | h | h
    · have hlt := normalized_monotone (div_pos hs'.1 hq') (hmono hs'.2 hs₁ h)
      linarith only [hlt, hnormalized, hnormalized']
    · exact h
    · have hlt := normalized_monotone (div_pos hs₀ hq) (hmono hs₁ hs'.2 h)
      linarith only [hlt, hnormalized, hnormalized']

#print axioms slope_completion
#print axioms branch_minima
#print axioms local_jet
#print axioms cubic_energy
#print axioms clipping_correction
#print axioms negativeBranch_expectation
#print axioms positiveBranch_expectation
#print axioms third_moment
#print axioms projectedQuartic_root

end

end MAIS.O51LocalBoundary
