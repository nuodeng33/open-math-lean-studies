import MAISO51Global

/-!
# Compact sublevels for O51

A sufficiently steep row costs more than the pure-storage variance, uniformly
over the cross coefficient and the bias. A strict sublevel below that row cost
therefore bounds the weights and then the biases. The box is uniform for all
nonnegative penalties.
-/

open MeasureTheory Set Filter
open scoped Interval Topology
open MAIS.PhaseSymmetry MAIS.O51Global

namespace MAIS.O51Attainment

noncomputable section

open MAIS.AlignmentFrontier (coordinateLaw)

private theorem coordinate_probability {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    IsProbabilityMeasure (coordinateLaw S) := by
  constructor
  simp only [coordinateLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_add hS (sub_nonneg.mpr hS')]
  norm_num

private theorem coordinate_support (S : ℝ) :
    ∀ᵐ x ∂coordinateLaw S, x ∈ Icc (0 : ℝ) 1 := by
  rw [coordinateLaw, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by simp) _,
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _⟩

private theorem law_support (S : ℝ) :
    ∀ᵐ p ∂featureLaw S, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
  filter_upwards [coordinate_support S] with x hx
  filter_upwards [coordinate_support S] with y hy
  exact ⟨hx, hy⟩

private theorem integrable_law {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Integrable f (featureLaw S) := by
  letI := featureLaw_probability hS hS'
  have hi := hf.continuousOn.integrableOn_compact (μ := featureLaw S)
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (law_support S)] at hi

private theorem integral_coordinate {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂coordinateLaw S) = S * f 0 + (1-S) * (∫ x in 0..1, f x) := by
  have h0 : Integrable f (Measure.dirac 0) := integrable_dirac (by finiteness)
  have hU : Integrable f (volume.restrict (Icc 0 1)) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  rw [coordinateLaw, integral_add_measure (h0.smul_measure ENNReal.ofReal_ne_top)
    (hU.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc,
    ENNReal.toReal_ofReal hS, ENNReal.toReal_ofReal (sub_nonneg.mpr hS')]
  rfl

private def tailWidth (S : ℝ) : ℝ := (1-S)/16

private def ownCap (S : ℝ) : ℝ := (1 + 1/tailWidth S) / tailWidth S

private def rowFloor (S : ℝ) : ℝ := (1-S) * (1-2*tailWidth S)^3/3

private theorem tailWidth_bounds {S : ℝ} (hS : 0 ≤ S) (hS' : S < 1) :
    0 < tailWidth S ∧ tailWidth S ≤ 1/16 := by
  unfold tailWidth
  constructor <;> linarith

private theorem rowFloor_bounds {S : ℝ} (hS : 0 ≤ S) (hS' : S < 1) :
    variance S < rowFloor S ∧ rowFloor S < (1-S)/3 := by
  obtain ⟨hd, hd'⟩ := tailWidth_bounds hS hS'
  have hq : 0 < 1-S := sub_pos.mpr hS'
  have hv : variance S = (1-S)*(1 - 12*tailWidth S)/3 := by
    unfold variance tailWidth
    ring
  have h₁ : 1-12*tailWidth S < (1-2*tailWidth S)^3 := by
    have h := mul_nonneg (sq_nonneg (tailWidth S))
      (show 0 ≤ 12-8*tailWidth S by linarith)
    nlinarith only [h, hd]
  have h₂ : (1-2*tailWidth S)^3 < 1 := by
    simpa using pow_lt_pow_left₀ (show 1-2*tailWidth S < 1 by linarith)
      (show 0 ≤ 1-2*tailWidth S by linarith) (by decide : 3 ≠ 0)
  constructor
  · rw [hv, rowFloor]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h₁ hq) (by norm_num)
  · unfold rowFloor
    exact div_lt_div_of_pos_right (by simpa using mul_lt_mul_of_pos_left h₂ hq) (by norm_num)

private theorem uniform_large_slope {d a : ℝ} (hd : 0 < d) (hd' : d ≤ 1/16)
    (ha : (1+1/d)/d ≤ a) (z : ℝ) :
    (1-2*d)^3/3 ≤ ∫ x in (0 : ℝ)..1, (relu (a*x+z)-x)^2 := by
  have ha₀ : 0 ≤ a := (div_nonneg (by positivity) hd.le).trans ha
  let f : ℝ → ℝ := fun x => (relu (a*x+z)-x)^2
  have hf : Continuous f := by dsimp [f, relu]; fun_prop
  have split_bound (l : ℝ) (h₀ : 0 ≤ l) (h₁ : l ≤ 1) :
      (∫ x in 0..l, f x) ≤ ∫ x in (0 : ℝ)..1, f x ∧
      (∫ x in l..1, f x) ≤ ∫ x in (0 : ℝ)..1, f x := by
    have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable 0 l) (hf.intervalIntegrable l 1)
    have hl := intervalIntegral.integral_nonneg (μ := volume) h₀ (fun x _ => show 0 ≤ f x from sq_nonneg _)
    have hr := intervalIntegral.integral_nonneg (μ := volume) h₁ (fun x _ => show 0 ≤ f x from sq_nonneg _)
    constructor <;> linarith
  change _ ≤ ∫ x in (0 : ℝ)..1, f x
  by_cases hc : a*(1-2*d)+z ≤ 0
  · have hleft : (∫ x in 0..(1-2*d), f x) = (1-2*d)^3/3 := by
      trans ∫ x in (0 : ℝ)..(1-2*d), x^2
      · apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by linarith : 0 ≤ 1-2*d)] at hx
        have hax := mul_le_mul_of_nonneg_left hx.2 ha₀
        dsimp only [f]
        rw [relu, max_eq_left (by linarith : a*x+z ≤ 0), zero_sub, neg_sq]
      · norm_num [integral_pow, div_eq_mul_inv]
    exact hleft.ge.trans (split_bound _ (by linarith) (by linarith)).1
  · have hinv : 1 ≤ 1/d := (le_div_iff₀ hd).mpr (by linarith)
    have ht : (1/d:ℝ) ≤ ∫ x in (1-d)..1, f x := by
      have H := intervalIntegral.integral_mono_on (μ := volume)
        (a := (1-d)) (b := 1) (by linarith)
        (continuous_const.intervalIntegrable _ _ (u := fun _ => (1/d)^2))
        (hf.intervalIntegrable _ _) (fun x hx => ?_)
      · rw [intervalIntegral.integral_const] at H
        have he : (1-(1-d)) • (1/d)^2 = 1/d := by
          simp only [smul_eq_mul]
          field_simp
          ring
        rwa [he] at H
      have hax : 1+1/d ≤ a*(x-(1-2*d)) := by
        calc
          _ ≤ a*d := (div_le_iff₀ hd).mp ha
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hx.1]) ha₀
      have hpre : 1+1/d ≤ a*x+z := by nlinarith only [lt_of_not_ge hc, hax]
      change (1/d)^2 ≤ (relu (a*x+z)-x)^2
      rw [relu, max_eq_right (by linarith : 0 ≤ a*x+z)]
      exact pow_le_pow_left₀ (by positivity) (by linarith [hx.2]) 2
    have hcub : (1-2*d)^3 ≤ 1 := by
      simpa using pow_le_pow_left₀ (show 0 ≤ 1-2*d by linarith)
        (show 1-2*d ≤ 1 by linarith) 3
    exact (show (1-2*d)^3/3 ≤ 1/d by linarith).trans
      (ht.trans (split_bound _ (by linarith) (by linarith)).2)

/-- The physical row loss is bounded above the pure variance for all sufficiently
large own slopes. The bound is independent of the cross coefficient and bias. -/
theorem large_own_slope_floor {S a : ℝ} (hS : 0 ≤ S) (hS' : S < 1) (ha : ownCap S ≤ a)
    (c b : ℝ) : rowFloor S ≤ rowRisk S a c b := by
  letI := coordinate_probability hS hS'.le
  let f : ℝ × ℝ → ℝ := fun p => (relu (a*p.1+c*p.2+b)-p.1)^2
  have hf : Continuous f := by dsimp [f, relu]; fun_prop
  have hI := integrable_law hS hS'.le hf
  change Integrable f ((coordinateLaw S).prod (coordinateLaw S)) at hI
  change rowFloor S ≤ ∫ p, f p ∂featureLaw S
  rw [featureLaw, integral_prod_symm f hI]
  have hbound (y : ℝ) : rowFloor S ≤ ∫ x, f (x,y) ∂coordinateLaw S := by
    have hcont : Continuous (fun x : ℝ => f (x,y)) := hf.comp (continuous_id.prodMk continuous_const)
    rw [integral_coordinate hS hS'.le hcont]
    have he : (fun x : ℝ => f (x,y)) = fun x => (relu (a*x+(c*y+b))-x)^2 := by
      funext x
      simp [f, add_assoc]
    rw [he]
    obtain ⟨hd, hd'⟩ := tailWidth_bounds hS hS'
    have H := uniform_large_slope hd hd' ha (c*y+b)
    have hh := mul_le_mul_of_nonneg_left H (sub_nonneg.mpr hS'.le)
    have h₀ : 0 ≤ S * f (0,y) := mul_nonneg hS (sq_nonneg _)
    calc
      rowFloor S = (1-S)*((1-2*tailWidth S)^3/3) := by unfold rowFloor; ring
      _ ≤ _ := hh.trans (le_add_of_nonneg_left h₀)
  have h := integral_mono (integrable_const (rowFloor S)) hI.integral_prod_right hbound
  have hm : (coordinateLaw S).real univ = 1 := by simp [measureReal_def]
  rw [integral_const, hm, one_smul] at h
  exact h


private theorem rowRisk_nonneg (S a c b : ℝ) : 0 ≤ rowRisk S a c b := by
  unfold rowRisk
  exact integral_nonneg fun _ => sq_nonneg _

private theorem preactivation_bound {a c A : ℝ} (ha : |a| ≤ A) (hc : |c| ≤ A)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    |a*p.1+c*p.2| ≤ 2*A := by
  have h₁ : |a*p.1| ≤ A := by
    rw [abs_mul, abs_of_nonneg hp.1.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hp.1.2).trans ha
  have h₂ : |c*p.2| ≤ A := by
    rw [abs_mul, abs_of_nonneg hp.2.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hp.2.2).trans hc
  exact (abs_add_le _ _).trans (by linarith only [h₁,h₂])

private theorem bounded_bias_of_small_row {S a c b A : ℝ}
    (hS : 0 ≤ S) (hS' : S < 1) (ha : |a| ≤ A) (hc : |c| ≤ A)
    (hr : rowRisk S a c b < rowFloor S) : b ∈ Icc (-2*A) (2*A+2) := by
  letI := featureLaw_probability hS hS'.le
  have hfloor := (rowFloor_bounds hS hS').2
  constructor
  · by_contra! hb
    have hEq : rowRisk S a c b = targetMoment S := by
      change (∫ p : ℝ × ℝ, (relu (a*p.1+c*p.2+b)-p.1)^2 ∂featureLaw S) = _
      unfold targetMoment
      apply integral_congr_ae
      filter_upwards [law_support S] with p hp
      have hpre := (abs_le.mp (preactivation_bound ha hc hp)).2
      rw [relu, max_eq_left (by linarith : a*p.1+c*p.2+b ≤ 0), zero_sub, neg_sq]
    rw [hEq, targetMoment_eq hS hS'.le] at hr
    linarith
  · by_contra! hb
    let f : ℝ × ℝ → ℝ := fun p => (relu (a*p.1+c*p.2+b)-p.1)^2
    have hI := integrable_law hS hS'.le (f := f) (by dsimp [f, relu]; fun_prop)
    have hh : (fun _ : ℝ × ℝ => (1:ℝ)) ≤ᵐ[featureLaw S] f := by
      filter_upwards [law_support S] with p hp
      have hpre := (abs_le.mp (preactivation_bound ha hc hp)).1
      change 1 ≤ (relu (a*p.1+c*p.2+b)-p.1)^2
      rw [relu, max_eq_right (by linarith : 0 ≤ a*p.1+c*p.2+b)]
      simpa using pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num)
        (show 1 ≤ a*p.1+c*p.2+b-p.1 by linarith [hp.1.2]) 2
    have H := integral_mono_ae (integrable_const 1) hI hh
    have hmass : (featureLaw S).real univ = 1 := by simp [measureReal_def]
    rw [integral_const, hmass, one_smul] at H
    change 1 ≤ rowRisk S a c b at H
    linarith

/-- Parameters in the original order, with the Euclidean product topology. -/
abbrev Network := ℝ × ℝ × ℝ × ℝ

/-- The weighted regularized physical objective in product coordinates. -/
def energy (S I penalty : ℝ) (p : Network) : ℝ :=
  objective S I penalty p.1 p.2.1 p.2.2.1 p.2.2.2

private theorem continuous_rowRisk {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    Continuous (fun t : ℝ × ℝ × ℝ => rowRisk S t.1 t.2.1 t.2.2) := by
  let K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let F : (ℝ × ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun t p =>
    (relu (t.1 * p.1 + t.2.1 * p.2 + t.2.2) - p.1) ^ 2
  letI := featureLaw_probability hS hS'
  have hF : Continuous F.uncurry := by dsimp [F, Function.uncurry, relu]; fun_prop
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hh := continuous_parametric_integral_of_continuous (μ := featureLaw S) hF hK
  rw [show (featureLaw S).restrict K = featureLaw S from
    Measure.restrict_eq_self_of_ae_mem (law_support S)] at hh
  exact hh

/-- Joint continuity in the penalty and the four physical parameters. -/
theorem energy_continuous {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (I : ℝ) :
    Continuous (fun q : ℝ × Network => energy S I q.1 q.2) := by
  have h₁ := (continuous_rowRisk hS hS').comp
    (show Continuous (fun q : ℝ × Network => (q.2.1^2, q.2.1*q.2.2.1, q.2.2.2.1)) by fun_prop)
  have h₂ := (continuous_rowRisk hS hS').comp
    (show Continuous (fun q : ℝ × Network => (q.2.2.1^2, q.2.1*q.2.2.1, q.2.2.2.2)) by fun_prop)
  have hp : Continuous (fun q : ℝ × Network => 2*q.1*(q.2.1*q.2.2.1)^2) := by fun_prop
  simpa only [energy, objective, Function.comp_apply] using
    (h₁.add (continuous_const.mul h₂)).add hp

/-- A positive margin above the best pure objective fits in one parameter box
for all nonnegative penalties, including zero. -/
theorem uniform_near_pure_box {S I : ℝ} (hS : 0 ≤ S) (hS' : S < 1) (hI : 0 < I) :
    ∃ ε > 0, ∃ K : Set Network, IsCompact K ∧
      ∀ penalty ≥ 0, {p | energy S I penalty p ≤ min 1 I * variance S + ε} ⊆ K := by
  let m : ℝ := min 1 I
  let B : ℝ := m * variance S
  let ε : ℝ := m * (rowFloor S - variance S)/2
  let A := ownCap S
  have hA : 0 ≤ A := by
    have hd := (tailWidth_bounds hS hS').1
    unfold A ownCap
    positivity
  let K : Set Network :=
    Icc (-A-1) (A+1) ×ˢ (Icc (-A-1) (A+1) ×ˢ (Icc (-2*A) (2*A+2) ×ˢ Icc (-2*A) (2*A+2)))
  have hm : 0 < m := lt_min zero_lt_one hI
  have hv := (rowFloor_bounds hS hS').1
  have hε : 0 < ε := div_pos (mul_pos hm (sub_pos.mpr hv)) (by norm_num)
  refine ⟨ε, hε, K, isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)), ?_⟩
  intro penalty hpen p hp
  rcases p with ⟨w₁,w₂,b₁,b₂⟩
  let c := w₁*w₂
  let L₁ := rowRisk S (w₁^2) c b₁
  let L₂ := rowRisk S (w₂^2) c b₂
  have hp' : L₁+I*L₂+2*penalty*c^2 ≤ B+ε := hp
  have hL₁ : 0 ≤ L₁ := rowRisk_nonneg ..
  have hL₂ : 0 ≤ L₂ := rowRisk_nonneg ..
  have hR : 0 ≤ 2*penalty*c^2 := by positivity
  have hcut : B+ε < m * rowFloor S := by
    dsimp only [B, ε]
    nlinarith only [mul_pos hm (sub_pos.mpr hv)]
  have hlo₁ : L₁ < rowFloor S := by
    by_contra! hh
    have ht := mul_le_mul_of_nonneg_left hh hm.le
    have hu : m * L₁ ≤ L₁ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) I) hL₁
    linarith only [ht, hu, hcut, hp', hR, mul_nonneg hI.le hL₂]
  have hlo₂ : L₂ < rowFloor S := by
    by_contra! hh
    have ht := mul_le_mul_of_nonneg_left hh hm.le
    have hu : m * L₂ ≤ I * L₂ := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) I) hL₂
    linarith only [ht, hu, hcut, hp', hR, hL₁]
  have hw₁ : w₁^2 ≤ A := by
    by_contra! ha
    exact (not_le_of_gt hlo₁) (large_own_slope_floor hS hS' ha.le c b₁)
  have hw₂ : w₂^2 ≤ A := by
    by_contra! ha
    exact (not_le_of_gt hlo₂) (large_own_slope_floor hS hS' ha.le c b₂)
  have hC : |c| ≤ A := by
    dsimp only [c]
    rw [abs_mul]
    nlinarith only [sq_nonneg (|w₁|-|w₂|), sq_abs w₁, sq_abs w₂, hw₁, hw₂]
  have hwbox (w : ℝ) (hw : w^2 ≤ A) : w ∈ Icc (-A-1) (A+1) := by
    have hh : |w| ≤ A+1 := by nlinarith only [sq_nonneg (|w|-1/2), sq_abs w, hw]
    exact ⟨by linarith [(abs_le.mp hh).1], (abs_le.mp hh).2⟩
  have hb₁ := bounded_bias_of_small_row hS hS' (by simpa using hw₁) hC hlo₁
  have hb₂ := bounded_bias_of_small_row hS hS' (by simpa using hw₂) hC hlo₂
  exact ⟨hwbox w₁ hw₁, hwbox w₂ hw₂, hb₁, hb₂⟩

/-- The joint near-pure sublevel is compact on every compact nonnegative penalty
interval. The same positive energy margin works for every interval. -/
theorem compact_joint_near_pure_sublevel {S I : ℝ} (hS : 0 ≤ S) (hS' : S < 1)
    (hI : 0 < I) : ∃ ε > 0, ∀ lower upper : ℝ, 0 ≤ lower →
      IsCompact {q : ℝ × Network | q.1 ∈ Icc lower upper ∧
        energy S I q.1 q.2 ≤ min 1 I * variance S + ε} := by
  obtain ⟨ε,hε,K,hK,hbox⟩ := uniform_near_pure_box hS hS' hI
  refine ⟨ε,hε,fun lower upper hn => ?_⟩
  have hboxCompact : IsCompact (Icc lower upper ×ˢ K) := isCompact_Icc.prod hK
  apply hboxCompact.of_isClosed_subset
  · exact (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_le (energy_continuous hS hS'.le I) continuous_const)
  · intro q hq
    exact ⟨hq.1,hbox q.1 (hn.trans hq.1.1) hq.2⟩

/-- A pure configuration attains the smaller weighted variance. -/
theorem pure_energy_exists {S I penalty : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    ∃ p : Network, (p.1 = 0 ∨ p.2.1 = 0) ∧
      energy S I penalty p = min 1 I * variance S := by
  have h := pure_objectives hS hS' I penalty
  rcases le_total 1 I with hI | hI
  · refine ⟨(0, 1, (1-S)/2, 0), Or.inl rfl, ?_⟩
    rw [min_eq_left hI, one_mul]
    exact h.2
  · refine ⟨(1, 0, 0, (1-S)/2), Or.inr rfl, ?_⟩
    rw [min_eq_right hI]
    exact h.1

/-- The original O51 objective has a global minimizer for every nonnegative
penalty and every positive importance at sparsity below one. -/
theorem globallyMinimizes_exists {S I penalty : ℝ}
    (hS : 0 ≤ S) (hS' : S < 1) (hI : 0 < I) (hpen : 0 ≤ penalty) :
    ∃ w₁ w₂ b₁ b₂, GloballyMinimizes S I penalty w₁ w₂ b₁ b₂ := by
  obtain ⟨ε,hε,K,hK,hbox⟩ := uniform_near_pure_box hS hS' hI
  let B := min 1 I * variance S
  let A : Set Network := {p | energy S I penalty p ≤ B+ε}
  have hmap : Continuous (fun p : Network => (penalty, p)) :=
    continuous_const.prodMk continuous_id
  have hC := (energy_continuous hS hS'.le I).comp hmap
  change Continuous (energy S I penalty) at hC
  have hAclosed : IsClosed A := isClosed_le hC continuous_const
  have hsub : A ⊆ K := hbox penalty hpen
  have hAc : IsCompact A := hK.of_isClosed_subset hAclosed hsub
  obtain ⟨p₀,_,hp₀⟩ := pure_energy_exists (penalty := penalty) (I := I) hS hS'.le
  have hp₀A : p₀ ∈ A := by
    change energy S I penalty p₀ ≤ B+ε
    rw [hp₀]
    exact le_add_of_nonneg_right hε.le
  obtain ⟨p,_,hmin⟩ := hAc.exists_isMinOn ⟨p₀,hp₀A⟩ hC.continuousOn
  have hp_le := isMinOn_iff.mp hmin p₀ hp₀A
  have hbound : energy S I penalty p ≤ B := hp_le.trans_eq hp₀
  have hglobal (v : Network) : energy S I penalty p ≤ energy S I penalty v := by
    by_cases hv : v ∈ A
    · exact isMinOn_iff.mp hmin v hv
    · change ¬energy S I penalty v ≤ B+ε at hv
      have h₁ : B ≤ B+ε := le_add_of_nonneg_right hε.le
      have h₂ : B+ε ≤ energy S I penalty v := (lt_of_not_ge hv).le
      exact hbound.trans (h₁.trans h₂)
  exact ⟨p.1,p.2.1,p.2.2.1,p.2.2.2,fun v₁ v₂ d₁ d₂ => hglobal (v₁,v₂,d₁,d₂)⟩

#print axioms large_own_slope_floor
#print axioms compact_joint_near_pure_sublevel
#print axioms globallyMinimizes_exists


private theorem relu_sub_le {u v : ℝ} (h : v ≤ u) : relu u - relu v ≤ u - v := by
  unfold relu
  by_cases hv : 0 ≤ v
  · rw [max_eq_right hv, max_eq_right (hv.trans h)]
  by_cases hu : 0 ≤ u
  · rw [max_eq_right hu, max_eq_left (le_of_not_ge hv)]
    linarith
  · rw [max_eq_left (le_of_not_ge hu), max_eq_left (le_of_not_ge hv)]
    linarith

private theorem centered_relu_covariance (x μ a k : ℝ) (ha : 0 ≤ a) :
    (x - μ) * (relu (a * x + k) - relu (a * μ + k)) ≤ a * (x - μ) ^ 2 := by
  rcases le_total μ x with h | h
  · have hl := relu_sub_le (show a * μ + k ≤ a * x + k by gcongr)
    have hm := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)
    nlinarith only [hm]
  · have hl := relu_sub_le (show a * x + k ≤ a * μ + k by gcongr)
    have hm := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)
    nlinarith only [hm]

private theorem coordinate_centered {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    (∫ x, x - (1-S)/2 ∂coordinateLaw S) = 0 := by
  rw [integral_coordinate hS hS' (f := fun x => x - (1-S)/2) (by fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

private theorem law_variance {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    (∫ p : ℝ × ℝ, (p.1 - (1-S)/2)^2 ∂featureLaw S) = variance S := by
  let μ := (1-S)/2
  have hμ : 0 ≤ μ := by dsimp [μ]; linarith
  have h := dropped_row_risk hS hS' μ
  change (∫ p : ℝ × ℝ, (relu (0*p.1+0*p.2+μ)-p.1)^2 ∂featureLaw S) =
    variance S + (relu μ - μ)^2 at h
  simp only [zero_mul, add_zero, zero_add, relu, max_eq_right hμ, sub_self, zero_pow
    (by decide : 2 ≠ 0), add_zero] at h
  calc
    _ = ∫ p : ℝ × ℝ, (μ-p.1)^2 ∂featureLaw S := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p => sub_sq_comm p.1 μ
    _ = _ := h

private def residualGap (S a c b : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 - relu (a * p.1 + c * p.2 + b) - (1-a)*(p.1-(1-S)/2)

private theorem rowRisk_ge_variance_add_gap {S a : ℝ}
    (hS : 0 ≤ S) (hS' : S ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1) (c b : ℝ) :
    variance S * (1-a)^2 + (∫ p, residualGap S a c b p ^ 2 ∂featureLaw S) ≤
      rowRisk S a c b := by
    let μ := (1-S)/2
    let l := 1-a
    let v : ℝ × ℝ → ℝ := fun p => (p.1-μ)^2
    let f : ℝ × ℝ → ℝ := fun p => (p.1-μ) * (μ-relu (a*μ+c*p.2+b))
    let e : ℝ × ℝ → ℝ := fun p => (relu (a*p.1+c*p.2+b)-p.1)^2
    have hv := integrable_law hS hS' (f := v) (by unfold v; fun_prop)
    have hf := integrable_law hS hS' (f := f) (by unfold f relu; fun_prop)
    have he := integrable_law hS hS' (f := e) (by unfold e relu; fun_prop)
    have hg := integrable_law hS hS' (f := fun p => residualGap S a c b p ^ 2)
      (by unfold residualGap relu; fun_prop)
    letI := coordinate_probability hS hS'
    have hf0 : (∫ p, f p ∂featureLaw S) = 0 := by
      unfold featureLaw
      dsimp only [f]
      rw [integral_prod_mul (fun x : ℝ => x-μ) (fun y : ℝ => μ-relu (a*μ+c*y+b)),
        coordinate_centered hS hS', zero_mul]
    have hlo : (∫ p, (l^2*v p+(2*l)*f p) + residualGap S a c b p ^ 2 ∂featureLaw S) ≤
        ∫ p, e p ∂featureLaw S := by
      apply integral_mono (((hv.const_mul _).add (hf.const_mul _)).add hg) he
      intro p
      have h := centered_relu_covariance p.1 μ a (c*p.2+b) ha
      simp only [← add_assoc] at h
      have h' : l*(p.1-μ)^2 + f p ≤ (p.1-μ)*(p.1-relu (a*p.1+c*p.2+b)) := by
        dsimp only [l,f]
        nlinarith only [h]
      have hm := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2*l by dsimp [l]; linarith)
      change (l^2*v p+(2*l)*f p) + residualGap S a c b p ^ 2 ≤ e p
      unfold v e residualGap
      dsimp only [μ, l] at hm ⊢
      nlinarith only [hm]
    have hsplit := integral_add ((hv.const_mul (l^2)).add (hf.const_mul (2*l))) hg
    simp only [Pi.add_apply] at hsplit
    rw [hsplit,
      integral_add (hv.const_mul _) (hf.const_mul _), integral_const_mul,
      integral_const_mul, hf0, mul_zero, add_zero, law_variance hS hS'] at hlo
    rw [mul_comm (variance S)]
    exact hlo

/-- The residual row variance retains the square of the clipped complement of its
own slope, regardless of the cross coefficient or the bias. -/
theorem rowRisk_ge_clipped_variance {S a : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    (ha : 0 ≤ a) (c b : ℝ) : variance S * (max 0 (1-a))^2 ≤ rowRisk S a c b := by
  by_cases ha' : a ≤ 1
  · rw [max_eq_right (sub_nonneg.mpr ha')]
    exact (le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))).trans
      (rowRisk_ge_variance_add_gap hS hS' ha ha' c b)
  · simpa only [max_eq_left (by linarith : 1-a ≤ 0), zero_pow (by decide : 2 ≠ 0),
      mul_zero] using rowRisk_nonneg S a c b

/-- A genuinely mixed row with slope below one has a strict variance gap.
On the own-zero atom, its residual is unequal to the comparison residual
on an open interval of the nuisance coordinate. -/
theorem rowRisk_gt_clipped_variance {S a c : ℝ} (hS : 0 < S) (hS' : S < 1)
    (ha : 0 ≤ a) (ha' : a < 1) (hc : c ≠ 0) (b : ℝ) :
    variance S * (1-a)^2 < rowRisk S a c b := by
  let g : ℝ × ℝ → ℝ := fun p => residualGap S a c b p ^ 2
  have hg : Continuous g := by unfold g residualGap relu; fun_prop
  have hg_int := integrable_law hS.le hS'.le hg
  have htarget : 0 < (1-a)*((1-S)/2) :=
    mul_pos (sub_pos.mpr ha') (by linarith)
  have hdiff : ∃ y ∈ Ioo (0 : ℝ) 1, g (0,y) ≠ 0 := by
    by_contra! h
    have he (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
        relu (c*y+b) = (1-a)*((1-S)/2) := by
      have hzero := (pow_eq_zero_iff (by decide : 2 ≠ 0)).1 (h y hy)
      simp only [residualGap, mul_zero, zero_add, zero_sub] at hzero
      linarith
    have hlinear (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : c*y+b = (1-a)*((1-S)/2) := by
      have hrelu := he y hy
      have hpos : 0 < c*y+b := by
        by_contra! hnon
        rw [relu, max_eq_left hnon] at hrelu
        linarith
      simpa only [relu, max_eq_right hpos.le] using hrelu
    apply hc
    linarith only [hlinear (1/3) (by constructor <;> norm_num),
      hlinear (2/3) (by constructor <;> norm_num)]
  obtain ⟨y, hy, hgy⟩ := hdiff
  let U : Set ℝ := {z | g (0,z) ≠ 0} ∩ Ioo 0 1
  have hU : IsOpen U :=
    ((isClosed_eq (hg.comp (continuous_const.prodMk continuous_id)) continuous_const).isOpen_compl).inter
      isOpen_Ioo
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y ⟨hgy, hy⟩
  let J := Ioo (y-ε) (y+ε)
  have hJU : J ⊆ U := by
    simpa [J, Real.ball_eq_Ioo] using hball
  have hpos₀ : 0 < coordinateLaw S ({0} : Set ℝ) := by
    unfold coordinateLaw
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (by simp : (0 : ℝ) ∈ ({0} : Set ℝ)), mul_one]
    exact (ENNReal.ofReal_pos.mpr hS).trans_le le_self_add
  have hposJ : 0 < coordinateLaw S J := by
    have hsub : J ⊆ Icc (0 : ℝ) 1 := fun z hz => Ioo_subset_Icc_self (hJU hz).2
    have hJmeas : MeasurableSet J := measurableSet_Ioo
    unfold coordinateLaw
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hJmeas, inter_eq_left.mpr hsub]
    rw [show volume J = ENNReal.ofReal (y+ε-(y-ε)) from Real.volume_Ioo]
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hS')).ne'
      (ENNReal.ofReal_pos.mpr (by linarith : 0 < y+ε-(y-ε))).ne').trans_le le_add_self
  have hprod : 0 < featureLaw S (({0} : Set ℝ) ×ˢ J) := by
    rw [featureLaw, Measure.prod_prod]
    exact ENNReal.mul_pos hpos₀.ne' hposJ.ne'
  have hsub : ({0} : Set ℝ) ×ˢ J ⊆ Function.support g := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    have hzero : x = 0 := hx
    subst x
    exact (hJU hz).1
  have hgap : 0 < ∫ p, g p ∂featureLaw S :=
    (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hg_int).2
      (hprod.trans_le (measure_mono hsub))
  exact (lt_add_of_pos_right _ hgap).trans_le (rowRisk_ge_variance_add_gap hS.le hS'.le ha ha'.le c b)

#print axioms rowRisk_ge_clipped_variance
#print axioms rowRisk_gt_clipped_variance

end
end MAIS.O51Attainment
