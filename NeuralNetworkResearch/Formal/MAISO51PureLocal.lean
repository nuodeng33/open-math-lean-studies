import MAISO51Sign
import MAISO51Attainment

/-!
# O51: physical risk near pure storage

The retained row has an exact quadratic expression with a cubic clipping
correction. The positive-part quadratic from the own-zero atom remains exact.
-/

open MeasureTheory Set Filter
open scoped Interval Topology
open MAIS.PhaseSymmetry MAIS.O51LocalBoundary MAIS.O51Sign
open MAIS.O51Attainment (Network)
open MAIS.O51Global (dropped_row_risk)
open MAIS.AlignmentFrontier (coordinateLaw)

namespace MAIS.O51PureLocal

noncomputable section

private theorem integral_affine_uniform (u z : ℝ) :
    (∫ x in (0 : ℝ)..1, (u*x+z)^2) = (u+3*z/2)^2/3+z^2/4 := by
  have he : (fun x : ℝ => (u*x+z)^2) = fun x => (u^2*x^2+2*u*z*x)+z^2 := by
    funext x
    ring
  have hc (f : ℝ → ℝ) (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
    hf.intervalIntegrable 0 1
  rw [he, intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

private theorem uniform_clipped_row {a z : ℝ} (ha : 0 < a) (hz : -a ≤ z) :
    (∫ x in (0 : ℝ)..1, (relu (a*x+z)-x)^2) =
      ((a-1)+3*z/2)^2/3+z^2/4-(a+1)/(3*a^2)*relu (-z)^3 := by
  by_cases hz₀ : 0 ≤ z
  · rw [show relu (-z) = 0 from max_eq_left (neg_nonpos.mpr hz₀)]
    simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero]
    rw [← integral_affine_uniform]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    change (relu (a*x+z)-x)^2 = ((a-1)*x+z)^2
    rw [show relu (a*x+z) = a*x+z from
      max_eq_right (add_nonneg (mul_nonneg ha.le hx.1) hz₀)]
    ring
  · have hr : 0 ≤ -z := neg_nonneg.mpr (le_of_not_ge hz₀)
    have h := clipping_correction a (-z) ha hr (neg_le.mp hz)
    have he (x : ℝ) : (x - relu (a*x-(-z)))^2 = (relu (a*x+z)-x)^2 := by
      rw [sub_neg_eq_add, sub_sq_comm]
    have hc (f : ℝ → ℝ) (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
      hf.intervalIntegrable 0 1
    simp_rw [he, sub_neg_eq_add] at h
    rw [intervalIntegral.integral_sub (hc _ (by unfold relu; fun_prop)) (hc _ (by fun_prop)),
      integral_affine_uniform] at h
    rw [show relu (-z) = -z from max_eq_right hr]
    linarith only [h, show -(a+1)*(-z)^3/(3*a^2) = -((a+1)/(3*a^2)*(-z)^3) by ring]

/-- The retained row's quadratic term before the clipping correction. -/
def retainedQuadratic (S a c b : ℝ) : ℝ :=
  (1-S) * (((a-1)+3*(b+c*mean S)/2)^2/3 + variance S*c^2 + (b+c*mean S)^2/4) +
    S * (∫ y, relu (c*y+b)^2 ∂coordinateLaw S)

/-- The cubic moment that corrects the continuous part of the retained row. -/
def lowerClippingMoment (S c b : ℝ) : ℝ :=
  ∫ y, relu (-(c*y+b))^3 ∂coordinateLaw S

/-- Exact retained-row risk as long as no nuisance offset clips the entire
uniform target interval. The atom and the cubic correction use the original
sparse-uniform nuisance law. -/
theorem rowRisk_eq_retainedQuadratic_sub_clipping {S a c b : ℝ}
    (hS : 0 ≤ S) (hS' : S ≤ 1) (ha : 0 < a) (hb : |c|+|b| ≤ a) :
    rowRisk S a c b = retainedQuadratic S a c b -
      ((1-S)*(a+1)/(3*a^2))*lowerClippingMoment S c b := by
  let z := fun y : ℝ => c*y+b
  let u := a-1
  let H := fun y : ℝ => relu (z y)^2
  let P := fun y : ℝ => (u+3*z y/2)^2
  let F := fun y : ℝ => (z y)^2
  let R := fun y : ℝ => relu (-(z y))^3
  let A := (a+1)/(3*a^2)
  have hH := continuous_coordinate (S := S) (f := H) (by unfold H z relu; fun_prop)
  have hP := continuous_coordinate (S := S) (f := P) (by unfold P z; fun_prop)
  have hF := continuous_coordinate (S := S) (f := F) (by unfold F z; fun_prop)
  have hR := continuous_coordinate (S := S) (f := R) (by unfold R z relu; fun_prop)
  rw [rowRisk_condition hS hS']
  calc
    _ = ∫ y, S*H y+((1-S)/3*P y+(1-S)/4*F y)-(1-S)*A*R y ∂coordinateLaw S := by
      apply integral_congr_ae
      filter_upwards [coordinate_support S] with y hy
      have hzlower : -a ≤ z y := by
        have hcy : |c*y| ≤ |c| := by
          rw [abs_mul, abs_of_nonneg hy.1]
          exact mul_le_of_le_one_right (abs_nonneg _) hy.2
        linarith only [neg_abs_le (c*y), neg_abs_le b, hcy, hb]
      unfold targetRisk
      rw [integral_coordinate hS hS' (by unfold relu; fun_prop)]
      rw [uniform_clipped_row ha hzlower]
      simp only [H, P, F, R, A, u, z, mul_zero, zero_add, sub_zero]
      ring
    _ = _ := by
      have hsum := integral_add (hH.const_mul S)
        ((hP.const_mul ((1-S)/3)).add (hF.const_mul ((1-S)/4)))
      have hsub := integral_sub
        ((hH.const_mul S).add ((hP.const_mul ((1-S)/3)).add (hF.const_mul ((1-S)/4))))
        (hR.const_mul ((1-S)*A))
      simp only [Pi.add_apply] at hsum hsub
      rw [hsub, hsum, integral_add (hP.const_mul ((1-S)/3)) (hF.const_mul ((1-S)/4))]
      simp only [integral_const_mul]
      have hP' : (∫ y, P y ∂coordinateLaw S) =
          variance S * (3*c/2)^2 + (u+3*(b+c*mean S)/2)^2 := by
        calc
          _ = ∫ y, (3*c/2*y+(u+3*b/2))^2 ∂coordinateLaw S := by
            apply integral_congr_ae
            exact Eventually.of_forall fun y => by unfold P z; ring
          _ = _ := by rw [coordinate_affine_square hS hS']; ring
      rw [hP', show (∫ y, F y ∂coordinateLaw S) =
        variance S*c^2+(b+c*mean S)^2 from coordinate_affine_square hS hS' c b]
      unfold retainedQuadratic lowerClippingMoment
      dsimp only [H, R, z, A, u]
      ring

private theorem relu_scale {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    relu (t*z) = t*relu z := by
  unfold relu
  rw [mul_max_of_nonneg 0 z ht, mul_zero]

private theorem hinge_scale_integral (S : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (f : ℝ → ℝ) :
    (∫ y, relu (t*f y)^2 ∂coordinateLaw S) =
      t^2 * (∫ y, relu (f y)^2 ∂coordinateLaw S) := by
  simp_rw [relu_scale ht, mul_pow, integral_const_mul]

/-- For a negative cross term the retained quadratic has exactly the paper's
negative branch value plus the square in the retained slope. -/
theorem retainedQuadratic_negative {S t : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    (ht : 0 ≤ t) (a z : ℝ) :
    retainedQuadratic S a (-t) (t*z) =
      (1-S)/3*((a-1)+3*t*(z-mean S)/2)^2 + t^2*negativeBranch S z := by
  have h (y : ℝ) : -t*y+t*z = t*(z-y) := by ring
  unfold retainedQuadratic
  simp_rw [h]
  rw [hinge_scale_integral S ht, integral_coordinate hS hS' (by unfold relu; fun_prop),
    negativeBranch_expectation]
  simp only [sub_zero]
  ring

/-- The reflected coefficient gives the corresponding positive branch. -/
theorem retainedQuadratic_positive {S t : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    (ht : 0 ≤ t) (a z : ℝ) :
    retainedQuadratic S a t (-t*z) =
      (1-S)/3*((a-1)+3*t*(mean S-z)/2)^2 + t^2*positiveBranch S z := by
  have h (y : ℝ) : t*y + -t*z = t*(y-z) := by ring
  unfold retainedQuadratic
  simp_rw [h]
  rw [hinge_scale_integral S ht, integral_coordinate hS hS' (by unfold relu; fun_prop),
    positiveBranch_expectation]
  simp only [zero_sub]
  ring

private theorem variance_nonneg {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) : 0 ≤ variance S := by
  unfold variance
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hS') (by linarith)) (by norm_num)

private theorem retainedQuadratic_nonneg {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    (a c b : ℝ) : 0 ≤ retainedQuadratic S a c b := by
  have hv := variance_nonneg hS hS'
  have hq := sub_nonneg.mpr hS'
  have hhinge : 0 ≤ ∫ y, relu (c*y+b)^2 ∂coordinateLaw S :=
    integral_nonneg fun _ => sq_nonneg _
  unfold retainedQuadratic
  positivity

/-- The negative minimum bounds every physical quadratic direction,
including cross coefficient zero and the positive-cross branch. -/
theorem minimumBranch_le_retainedQuadratic {S z₀ : ℝ} (hS : 0 < S) (hS' : S < 1)
    (hz₀ : z₀ ∈ Ioo 0 (mean S)) (hz : stationary S z₀ = 0) (a c b : ℝ) :
    c^2 * negativeBranch S z₀ ≤ retainedQuadratic S a c b := by
  have hneg (z : ℝ) : negativeBranch S z₀ ≤ negativeBranch S z := by
    by_cases h : z = z₀
    · rw [h]
    · exact (negativeBranch_strict_min hS hS' hz₀ hz h).le
  have hpos (z : ℝ) : negativeBranch S z₀ ≤ positiveBranch S z := by
    have hh : positiveBranch S (1/2) ≤ positiveBranch S z := by
      by_cases h : z = 1/2
      · rw [h]
      · exact (positiveBranch_strict_min hS hS' h).le
    exact (negativeBranch_lt_positiveBranch hS hS' hz₀ hz _).le.trans hh
  rcases lt_trichotomy c 0 with hc | hc | hc
  · let t := -c
    have ht : 0 < t := neg_pos.mpr hc
    have hc' : c = -t := (neg_neg _).symm
    have hb : b = t*(b/t) := by field_simp [ht.ne']
    conv_rhs => rw [hc', hb, retainedQuadratic_negative hS.le hS'.le ht.le]
    have hh := mul_le_mul_of_nonneg_left (hneg (b/t)) (sq_nonneg t)
    have hs : 0 ≤ (1-S)/3*((a-1)+3*t*(b/t-mean S)/2)^2 :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hS'.le) (by norm_num)) (sq_nonneg _)
    rw [show t^2 = c^2 from neg_sq c] at hh
    linarith only [hh, hs]
  · rw [hc]
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using
      retainedQuadratic_nonneg hS.le hS'.le a 0 b
  · have hb : b = -c*(-b/c) := by field_simp [hc.ne']
    conv_rhs => rw [hb, retainedQuadratic_positive hS.le hS'.le hc.le]
    have hh := mul_le_mul_of_nonneg_left (hpos (-b/c)) (sq_nonneg c)
    have hs : 0 ≤ (1-S)/3*((a-1)+3*c*(mean S-(-b/c))/2)^2 :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hS'.le) (by norm_num)) (sq_nonneg _)
    linarith only [hh, hs]

/-- After bounding the own slope away from zero, the cubic correction is at
most eight times the maximum nuisance offset times the retained quadratic.
This bound applies uniformly, including directions with zero cross term. -/
theorem rowRisk_retainedQuadratic_bounds {S a c b : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    (ha : 1/2 ≤ a) (hab : |c|+|b| ≤ a) :
    (1-8*(|c|+|b|))*retainedQuadratic S a c b ≤ rowRisk S a c b ∧
      rowRisk S a c b ≤ retainedQuadratic S a c b := by
  let r := |c|+|b|
  let q := 1-S
  let A := (a+1)/(3*a^2)
  let M := lowerClippingMoment S c b
  let F := fun y : ℝ => (c*y+b)^2
  have ha' : 0 < a := (by norm_num : (0:ℝ) < 1/2).trans_le ha
  have hr : 0 ≤ r := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hq : 0 ≤ q := sub_nonneg.mpr hS'
  have hA : 0 ≤ A := by unfold A; positivity
  have hA₂ : A ≤ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 3*a^2)).2
    nlinarith only [mul_nonneg (show 0 ≤ 2*a-1 by linarith) (show 0 ≤ 3*a+1 by positivity)]
  have hM : 0 ≤ M := integral_nonneg fun _ => pow_nonneg (le_max_left _ _) _
  have hF : 0 ≤ ∫ y, F y ∂coordinateLaw S := integral_nonneg fun _ => sq_nonneg _
  have hm : M ≤ r*(∫ y, F y ∂coordinateLaw S) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (continuous_coordinate (by unfold relu; fun_prop))
      ((continuous_coordinate (f := F) (by unfold F; fun_prop)).const_mul r)
    filter_upwards [coordinate_support S] with y hy
    have hcy : |c*y| ≤ |c| := by
      rw [abs_mul, abs_of_nonneg hy.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hy.2
    have hbound : |c*y+b| ≤ r := (abs_add_le _ _).trans (add_le_add_right hcy _)
    have hrelu : 0 ≤ relu (-(c*y+b)) := le_max_left _ _
    have hrelu_le : relu (-(c*y+b)) ≤ |c*y+b| :=
      max_le (abs_nonneg _) (neg_le_abs _)
    have hs : relu (-(c*y+b))^2 ≤ F y := by
      simpa only [F, sq_abs] using pow_le_pow_left₀ hrelu hrelu_le 2
    calc
      _ = relu (-(c*y+b))*relu (-(c*y+b))^2 := by ring
      _ ≤ r*F y := mul_le_mul (hrelu_le.trans hbound) hs (sq_nonneg _) hr
  have hquad : q/4*(∫ y, F y ∂coordinateLaw S) ≤ retainedQuadratic S a c b := by
    rw [show (∫ y, F y ∂coordinateLaw S) =
      variance S*c^2+(b+c*mean S)^2 from coordinate_affine_square hS hS' c b]
    unfold retainedQuadratic
    have hv := variance_nonneg hS hS'
    have hslope : 0 ≤ q*(((a-1)+3*(b+c*mean S)/2)^2/3) := by positivity
    have hvar : 0 ≤ q*(variance S*c^2) := by positivity
    have hhinge : 0 ≤ S*(∫ y, relu (c*y+b)^2 ∂coordinateLaw S) :=
      mul_nonneg hS (integral_nonneg fun _ => sq_nonneg _)
    nlinarith only [hslope, hvar, hhinge]
  have hcorr : q*A*M ≤ 8*r*retainedQuadratic S a c b := by
    calc
      _ ≤ q*2*(r*(∫ y, F y ∂coordinateLaw S)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hA₂ hq) hm hM (by positivity)
      _ = 8*r*(q/4*(∫ y, F y ∂coordinateLaw S)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hquad (by positivity)
  have he : rowRisk S a c b = retainedQuadratic S a c b - q*A*M := by
    rw [rowRisk_eq_retainedQuadratic_sub_clipping hS hS' ha' hab]
    unfold q A M
    ring
  constructor
  · rw [he]
    nlinarith only [hcorr]
  · rw [he]
    exact sub_le_self _ (by positivity)

/-- Zero risk with a vanishing cross term forces the identity row. -/
theorem rowRisk_zero_identity {S a b : ℝ} (hS : 0 ≤ S) (hS' : S < 1)
    (hz : rowRisk S a 0 b = 0) : a = 1 ∧ b = 0 := by
  let f := fun x : ℝ => (relu (a*x+b)-x)^2
  have hf : Continuous f := by unfold f relu; fun_prop
  letI := coordinate_probability hS hS'.le
  rw [rowRisk_condition hS hS'.le] at hz
  simp only [zero_mul, zero_add, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul] at hz
  change (∫ x, f x ∂coordinateLaw S) = 0 at hz
  rw [integral_coordinate hS hS'.le hf] at hz
  have hi := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    (fun (x : ℝ) _ => sq_nonneg (relu (a*x+b)-x))
  have hj : (∫ x in (0:ℝ)..1, f x) = 0 := by
    rcases eq_or_lt_of_le hi with h | h
    · exact h.symm
    · have hh := mul_pos (sub_pos.mpr hS') h
      linarith only [hz, hh, mul_nonneg hS (sq_nonneg (relu (a*0+b)-0))]
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
    (Eventually.of_forall (fun _ => sq_nonneg _)) (hf.intervalIntegrable 0 1)).1 hj
  have hpoint := Measure.eqOn_Ioc_of_ae_eq volume hae hf.continuousOn continuous_const.continuousOn
  have hline (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : a*x+b = x := by
    have hzero : f x = 0 := hpoint hx
    have he : relu (a*x+b) = x :=
      sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).1 hzero)
    have hpos : 0 < a*x+b := by
      by_contra! hn
      rw [show relu (a*x+b) = 0 from max_eq_left hn] at he
      exact hx.1.ne he
    rwa [show relu (a*x+b) = a*x+b from max_eq_right hpos.le] at he
  have h₁ := hline (1/2) (by constructor <;> norm_num)
  have h₂ := hline 1 (by constructor <;> norm_num)
  constructor <;> linarith only [h₁, h₂]

/-- With the retained feature written first, use its importance and the
dropped feature's importance directly. -/
def weightedEnergy (S J m penalty : ℝ) (x : Network) : ℝ :=
  J * rowRisk S (x.1^2) (x.1*x.2.1) x.2.2.1 +
    m * rowRisk S (x.2.1^2) (x.1*x.2.1) x.2.2.2 + 2*penalty*(x.1*x.2.1)^2

theorem first_axis_baseline_le {S J m penalty : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    (hJ : 0 ≤ J) (hm : 0 ≤ m) {x : Network} (hw₂ : x.2.1 = 0) :
    m*variance S ≤ weightedEnergy S J m penalty x := by
  simp only [weightedEnergy, hw₂, mul_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero, dropped_row_risk hS hS']
  have h₁ : 0 ≤ rowRisk S (x.1^2) 0 x.2.2.1 := integral_nonneg fun _ => sq_nonneg _
  nlinarith only [mul_nonneg hJ h₁, mul_nonneg hm (sq_nonneg (relu x.2.2.2-(1-S)/2))]

/-- At a pure tie on the first axis the retained row is the identity and
the dropped row outputs the mean. -/
theorem first_axis_eq_of_tie {S J m penalty : ℝ} (hS : 0 ≤ S) (hS' : S < 1)
    (hJ : 0 < J) (hm : 0 < m) {x : Network} (hw₂ : x.2.1 = 0)
    (he : weightedEnergy S J m penalty x = m*variance S) :
    x.1^2 = 1 ∧ x.2.2.1 = 0 ∧ x.2.2.2 = mean S := by
  simp only [weightedEnergy, hw₂, mul_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero, dropped_row_risk hS hS'.le] at he
  change J * rowRisk S (x.1^2) 0 x.2.2.1 +
    m * (variance S + (relu x.2.2.2 - mean S)^2) = m*variance S at he
  have hr : 0 ≤ rowRisk S (x.1^2) 0 x.2.2.1 := integral_nonneg fun _ => sq_nonneg _
  have hrow : rowRisk S (x.1^2) 0 x.2.2.1 = 0 := by
    rcases eq_or_lt_of_le hr with h | h
    · exact h.symm
    · nlinarith only [he, mul_pos hJ h, mul_nonneg hm.le (sq_nonneg (relu x.2.2.2 - mean S))]
  have hrelu : relu x.2.2.2 = mean S := by
    rw [hrow, mul_zero, zero_add] at he
    by_contra hd
    nlinarith only [he, mul_pos hm (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))]
  have hm' : 0 < mean S := by unfold mean; linarith
  have hb : 0 < x.2.2.2 := by
    by_contra! hn
    rw [show relu x.2.2.2 = 0 from max_eq_left hn] at hrelu
    exact hm'.ne' hrelu.symm
  obtain ⟨hw, hb₁⟩ := rowRisk_zero_identity hS hS' hrow
  exact ⟨hw, hb₁,
    (show relu x.2.2.2 = x.2.2.2 from max_eq_right hb.le).symm.trans hrelu⟩

set_option maxHeartbeats 750000 in
/-- Above the directional endpoint, a pure identity row is a strict local
minimum of the physical objective. -/
theorem first_axis_locally_gt {S z₀ J m penalty : ℝ} (hS : 0 < S) (hS' : S < 1)
    (hz₀ : z₀ ∈ Ioo 0 (mean S)) (hz : stationary S z₀ = 0)
    (hJ : 0 < J) (hm : 0 < m)
    (hpenalty : (m*variance S-J*negativeBranch S z₀)/2 < penalty)
    {x : Network} (ha : x.1^2 = 1) (hw₂ : x.2.1 = 0)
    (hb₁ : x.2.2.1 = 0) (hb₂ : x.2.2.2 = mean S) :
    ∀ᶠ y in 𝓝 x, y ≠ x → m*variance S < weightedEnergy S J m penalty y := by
  let H := negativeBranch S z₀
  let B := m*variance S
  let a := fun y : Network => y.1^2
  let c := fun y : Network => y.1*y.2.1
  let r := fun y : Network => |c y|+|y.2.2.1|
  let G := fun y : Network => (J*(1-8*r y)*H+2*penalty+B)*a y-2*B
  have hac : Continuous a := by unfold a; fun_prop
  have hcc : Continuous c := by unfold c; fun_prop
  have hrc : Continuous r := hcc.abs.add (by fun_prop)
  have hGc : Continuous G := by unfold G; fun_prop
  have hrowc : Continuous (fun y : Network => -(min 0 (c y))) :=
    (continuous_const.min hcc).neg
  have hB : 0 ≤ B := mul_nonneg hm.le (variance_nonneg hS.le hS'.le)
  have hlocA : {y | (1/2 : ℝ) < a y} ∈ 𝓝 x :=
    (isOpen_lt continuous_const hac).mem_nhds (by simpa [a, ha] using (by norm_num : (1:ℝ)/2 < 1))
  have hlocR : {y | r y < (1/8 : ℝ)} ∈ 𝓝 x :=
    (isOpen_lt hrc continuous_const).mem_nhds (by simp [r, c, hw₂, hb₁])
  have hlocG : {y | 0 < G y} ∈ 𝓝 x := by
    apply (isOpen_lt continuous_const hGc).mem_nhds
    change 0 < G x
    simp [G, r, c, a, ha, hw₂, hb₁, B, H]
    linarith only [hpenalty]
  have hlocB : {y : Network | -(min 0 (c y)) < y.2.2.2} ∈ 𝓝 x :=
    (isOpen_lt hrowc (by fun_prop)).mem_nhds (by
      change -(min 0 (c x)) < x.2.2.2
      simp [c, hw₂, hb₂, mean]
      linarith)
  have hlocSign : {y : Network | 0 < x.1*y.1} ∈ 𝓝 x := by
    have hsignC : Continuous (fun y : Network => x.1*y.1) := by fun_prop
    apply (isOpen_lt continuous_const hsignC).mem_nhds
    change 0 < x.1*x.1
    rw [← pow_two, ha]
    exact zero_lt_one
  filter_upwards [hlocA, hlocR, hlocG, hlocB, hlocSign] with y hyA hyR hyG hyB hySign
  intro hyx
  change (1/2:ℝ) < a y at hyA
  change r y < (1/8:ℝ) at hyR
  change 0 < G y at hyG
  change -min 0 (c y) < y.2.2.2 at hyB
  change 0 < x.1*y.1 at hySign
  let d := y.2.1^2
  have hd : 0 ≤ d := sq_nonneg _
  have hprod : a y*d = (c y)^2 := by unfold a d c; ring
  have hrab : r y ≤ a y := by linarith only [hyA, hyR]
  have hρ : 0 ≤ 1-8*r y := by linarith only [hyR]
  have hret := (rowRisk_retainedQuadratic_bounds hS.le hS'.le hyA.le hrab).1
  have hmin := minimumBranch_le_retainedQuadratic hS hS' hz₀ hz (a y) (c y) y.2.2.1
  have hweighted := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hmin hρ).trans hret) hJ.le
  have hdrop : B*((d-1)^2+(c y)^2) ≤ m*rowRisk S d (c y) y.2.2.2 := by
    rw [rowRisk_of_nonnegative_preactivation hS.le hS'.le hd hyB.le]
    have hq' := mul_nonneg hm.le (sq_nonneg (y.2.2.2+(d-1+c y)*mean S))
    unfold B
    nlinarith only [hq']
  have hgap : 2*B*d ≤ (J*(1-8*r y)*H+2*penalty+B)*(c y)^2 := by
    have h := mul_le_mul_of_nonneg_right (sub_pos.mp hyG).le hd
    change 2*B*d ≤ ((J*(1-8*r y)*H+2*penalty+B)*a y)*d at h
    simpa only [mul_assoc, hprod] using h
  have hdd := mul_nonneg hB (sq_nonneg d)
  change J*((1-8*r y)*((c y)^2*H)) ≤ J*rowRisk S (a y) (c y) y.2.2.1 at hweighted
  have hge : B ≤ weightedEnergy S J m penalty y := by
    change B ≤ J*rowRisk S (a y) (c y) y.2.2.1 +
      m*rowRisk S d (c y) y.2.2.2 + 2*penalty*(c y)^2
    nlinarith only [hweighted, hdrop, hgap, hdd]
  by_cases hzero : y.2.1 = 0
  · refine lt_of_le_of_ne hge ?_
    intro htie
    obtain ⟨hyA', hyb₁, hyb₂⟩ := first_axis_eq_of_tie hS.le hS' hJ hm hzero htie.symm
    have hw : y.1 = x.1 := by
      have he : (y.1-x.1)*(y.1+x.1) = 0 := by nlinarith only [hyA', ha]
      have hs : y.1+x.1 ≠ 0 := by
        intro hs
        have hyw : y.1 = -x.1 := by linarith only [hs]
        rw [hyw] at hySign
        nlinarith only [hySign, sq_nonneg x.1]
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hs)
    apply hyx
    exact Prod.ext hw (Prod.ext (hzero.trans hw₂.symm)
      (Prod.ext (hyb₁.trans hb₁.symm) (hyb₂.trans hb₂.symm)))
  · have hgap' : 2*B*d < (J*(1-8*r y)*H+2*penalty+B)*(c y)^2 := by
      have h := mul_lt_mul_of_pos_right (sub_pos.mp hyG) (sq_pos_of_ne_zero hzero)
      change 2*B*d < ((J*(1-8*r y)*H+2*penalty+B)*a y)*d at h
      simpa only [mul_assoc, hprod] using h
    change B < J*rowRisk S (a y) (c y) y.2.2.1 +
      m*rowRisk S d (c y) y.2.2.2 + 2*penalty*(c y)^2
    nlinarith only [hweighted, hdrop, hgap', hdd]

set_option maxHeartbeats 900000 in
/-- A negative-cross physical perturbation realizes strict improvement
below its directional endpoint. The dropped bias is chosen to remove
its squared mean residual. -/
theorem exists_weightedEnergy_lt_of_lt_endpoint {S z J m penalty : ℝ}
    (hS : 0 ≤ S) (hS' : S < 1) (hJ : 0 < J)
    (hp : penalty < (m*variance S-J*negativeBranch S z)/2) :
    ∃ x : Network, weightedEnergy S J m penalty x < m*variance S := by
  let B := m*variance S
  let H := negativeBranch S z
  let a := fun t : ℝ => 1+3*t*(mean S-z)/2
  let d := fun t : ℝ => t^2/a t
  let b₂ := fun t : ℝ => (1-d t+t)*mean S
  let G := fun t : ℝ => (a t)^2*(J*H+2*penalty+B)-2*a t*B+B*t^2
  have ha0 : a 0 = 1 := by simp [a]
  have hd0 : d 0 = 0 := by simp [d]
  have hμ : 0 < mean S := by unfold mean; linarith
  have haC : Continuous a := by unfold a; fun_prop
  have hdC : ContinuousAt d 0 := (continuous_pow 2).continuousAt.div
    haC.continuousAt (by rw [ha0]; norm_num)
  have hb₂C : ContinuousAt b₂ 0 := by unfold b₂; fun_prop
  have hGC : Continuous G := by unfold G; fun_prop
  have hnearA : ∀ᶠ t in 𝓝 (0 : ℝ), 1/2 < a t :=
    continuousAt_const.eventually_lt haC.continuousAt (by rw [ha0]; norm_num)
  have hnearR : ∀ᶠ t in 𝓝 (0 : ℝ), |-t|+|t*z| < a t :=
    (show ContinuousAt (fun t : ℝ => |-t|+|t*z|) 0 by fun_prop).eventually_lt
      haC.continuousAt (by simp [ha0])
  have hnearB : ∀ᶠ t in 𝓝 (0 : ℝ), t < b₂ t :=
    continuous_id.continuousAt.eventually_lt hb₂C (by simpa [b₂, hd0] using hμ)
  have hnearG : ∀ᶠ t in 𝓝 (0 : ℝ), G t < 0 :=
    hGC.continuousAt.eventually_lt continuousAt_const (by
      simp [G, ha0, B, H]
      linarith only [hp])
  letI : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 1/2 < a t ∧
      |-t|+|t*z| < a t ∧ t < b₂ t ∧ G t < 0 := by
    filter_upwards [self_mem_nhdsWithin, hnearA.filter_mono nhdsWithin_le_nhds,
      hnearR.filter_mono nhdsWithin_le_nhds, hnearB.filter_mono nhdsWithin_le_nhds,
      hnearG.filter_mono nhdsWithin_le_nhds] with t ht htA htR htB htG
    exact ⟨ht, htA, htR, htB, htG⟩
  obtain ⟨t, ht, htA, htR, htB, htG⟩ := hnear.exists
  have ha' : 0 < a t := (by norm_num : (0:ℝ) < 1/2).trans htA
  have hsqrt := Real.sqrt_pos.2 ha'
  let x : Network := (Real.sqrt (a t), -t / Real.sqrt (a t), t*z, b₂ t)
  have hwa : x.1^2 = a t := Real.sq_sqrt ha'.le
  have hwc : x.1*x.2.1 = -t := by
    change Real.sqrt (a t)*(-t/Real.sqrt (a t)) = -t
    field_simp [hsqrt.ne']
  have hwd : x.2.1^2 = d t := by
    change (-t/Real.sqrt (a t))^2 = t^2/a t
    rw [div_pow, neg_sq, Real.sq_sqrt ha'.le]
  have hquad : retainedQuadratic S (a t) (-t) (t*z) = t^2*H := by
    rw [retainedQuadratic_negative hS hS'.le ht.le]
    have hs : (a t-1)+3*t*(z-mean S)/2 = 0 := by unfold a; ring
    simp [hs, H]
  have hret := (rowRisk_retainedQuadratic_bounds hS hS'.le htA.le htR.le).2
  rw [hquad] at hret
  have hdrop : rowRisk S (d t) (-t) (b₂ t) =
      variance S*((d t-1)^2+t^2) := by
    have hd : 0 ≤ d t := div_nonneg (sq_nonneg _) ha'.le
    have haff : -min 0 (-t) ≤ b₂ t := by
      rw [min_eq_right (neg_nonpos.mpr ht.le), neg_neg]
      exact htB.le
    rw [rowRisk_of_nonnegative_preactivation hS hS'.le hd haff]
    have hb : b₂ t+(d t-1+ -t)*mean S = 0 := by unfold b₂; ring
    simp only [hb, zero_pow (by decide : 2 ≠ 0), add_zero, neg_sq]
  have hphysical : weightedEnergy S J m penalty x ≤
      (J*H+2*penalty)*t^2 + B*((d t-1)^2+t^2) := by
    unfold weightedEnergy
    rw [hwa, hwd, hwc, show x.2.2.1 = t*z from rfl, show x.2.2.2 = b₂ t from rfl, hdrop, neg_sq]
    have hh := mul_le_mul_of_nonneg_left hret hJ.le
    unfold B
    nlinarith only [hh]
  have hform : (J*H+2*penalty)*t^2 + B*((d t-1)^2+t^2) =
      B+(t^2/(a t)^2)*G t := by
    unfold G d
    field_simp [ha'.ne']
    ring
  refine ⟨x, hphysical.trans_lt ?_⟩
  rw [hform]
  exact add_lt_of_neg_right B (mul_neg_of_pos_of_neg (div_pos (sq_pos_of_pos ht)
    (sq_pos_of_pos ha')) htG)

end

#print axioms MAIS.O51PureLocal.rowRisk_eq_retainedQuadratic_sub_clipping
#print axioms MAIS.O51PureLocal.minimumBranch_le_retainedQuadratic
#print axioms MAIS.O51PureLocal.rowRisk_retainedQuadratic_bounds
#print axioms MAIS.O51PureLocal.first_axis_eq_of_tie
#print axioms MAIS.O51PureLocal.first_axis_locally_gt
#print axioms MAIS.O51PureLocal.exists_weightedEnergy_lt_of_lt_endpoint

end MAIS.O51PureLocal
