module

public import O45CosineBridge
public import MAISO45
public import MAISO51Global

@[expose] public section

/-!
# The tied scalar training objective in the O45 transfer example
-/

open MeasureTheory Set Filter
open scoped Interval
open MAIS.PhaseSymmetry
open MAIS.AlignmentFrontier (coordinateLaw)

namespace MAIS.O45Transfer

noncomputable section

def inputMean (S : ℝ) : ℝ := (1 - S) / 2

private instance coordinateLawFinite (S : ℝ) : IsFiniteMeasure (coordinateLaw S) := by
  unfold coordinateLaw
  let : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  let : IsFiniteMeasure (ENNReal.ofReal S • Measure.dirac (0 : ℝ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (ENNReal.ofReal (1 - S) • volume.restrict (Icc (0 : ℝ) 1)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

private theorem coordinate_probability {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    IsProbabilityMeasure (coordinateLaw S) := by
  constructor
  simp only [coordinateLaw, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_add hS (sub_nonneg.mpr hS')]
  norm_num

private theorem coordinate_ae_unit (S : ℝ) :
    ∀ᵐ x ∂coordinateLaw S, x ∈ Icc (0 : ℝ) 1 := by
  rw [coordinateLaw, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by simp) _,
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _⟩

private theorem law_ae_unit (S : ℝ) :
    ∀ᵐ p ∂featureLaw S, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
  filter_upwards [coordinate_ae_unit S] with x hx
  filter_upwards [coordinate_ae_unit S] with y hy
  exact ⟨hx, hy⟩

private theorem integrable_coordinate {S : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (coordinateLaw S) := by
  have h := hf.continuousOn.integrableOn_compact (μ := coordinateLaw S)
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (coordinate_ae_unit S)] at h

private theorem integrable_law {S : ℝ} {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f (featureLaw S) := by
  let : IsFiniteMeasure (featureLaw S) := by unfold featureLaw; infer_instance
  have h := hf.continuousOn.integrableOn_compact (μ := featureLaw S)
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (law_ae_unit S)] at h

private theorem coordinate_integral {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂coordinateLaw S) = S * f 0 + (1 - S) * ∫ x in 0..1, f x := by
  have h0 : Integrable f (Measure.dirac (0 : ℝ)) := integrable_dirac (by finiteness)
  have hu : Integrable f (volume.restrict (Icc (0 : ℝ) 1)) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  rw [coordinateLaw, integral_add_measure (h0.smul_measure ENNReal.ofReal_ne_top)
    (hu.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc,
    ENNReal.toReal_ofReal hS, ENNReal.toReal_ofReal (sub_nonneg.mpr hS'), smul_eq_mul, smul_eq_mul]

private theorem coordinate_centered {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    (∫ x, x - inputMean S ∂coordinateLaw S) = 0 := by
  rw [coordinate_integral hS hS' (f := fun x => x - inputMean S) (by fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    integral_id, intervalIntegral.integral_const]
  simp only [inputMean, smul_eq_mul]
  ring

private theorem law_variance {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    (∫ p : ℝ × ℝ, (p.1 - inputMean S) ^ 2 ∂featureLaw S) = variance S := by
  have h := O51Global.dropped_row_risk hS hS' (inputMean S)
  have hm : 0 ≤ inputMean S := by unfold inputMean; linarith
  change (∫ p : ℝ × ℝ, (relu (0 * p.1 + 0 * p.2 + inputMean S) - p.1) ^ 2
    ∂featureLaw S) = _ at h
  simp only [zero_mul, add_zero, zero_add, relu, max_eq_right hm] at h
  calc
    _ = ∫ p : ℝ × ℝ, (inputMean S - p.1) ^ 2 ∂featureLaw S := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p => sub_sq_comm p.1 (inputMean S)
    _ = _ := by simpa [inputMean] using h

private theorem relu_sub_le {u v : ℝ} (h : v ≤ u) : relu u - relu v ≤ u - v := by
  unfold relu
  by_cases hv : 0 ≤ v
  · rw [max_eq_right hv, max_eq_right (hv.trans h)]
  by_cases hu : 0 ≤ u
  · rw [max_eq_right hu, max_eq_left (le_of_not_ge hv)]
    linarith
  · rw [max_eq_left (le_of_not_ge hu), max_eq_left (le_of_not_ge hv)]
    linarith

private theorem centered_relu_bound (x μ a k : ℝ) (ha : 0 ≤ a) :
    (x - μ) * (relu (a * x + k) - relu (a * μ + k)) ≤ a * (x - μ) ^ 2 := by
  rcases le_total μ x with h | h
  · have hl := relu_sub_le (show a * μ + k ≤ a * x + k by gcongr)
    have hm := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)
    nlinarith only [hm]
  · have hl := relu_sub_le (show a * x + k ≤ a * μ + k by gcongr)
    have hm := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)
    nlinarith only [hm]

/-- Conditioning on the nuisance coordinate, the row prediction is
a-Lipschitz in its target. Centering at the feature mean gives the
population variance bound without introducing independent copies. -/
theorem rowRisk_ge_variance {S a : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (ha : 0 ≤ a)
    (c b : ℝ) : variance S - 2 * a * variance S ≤ rowRisk S a c b := by
  let μ := inputMean S
  let v := fun p : ℝ × ℝ => (p.1 - μ) ^ 2
  let f := fun p : ℝ × ℝ => (p.1 - μ) * (relu (a * μ + c * p.2 + b) - μ)
  let e := fun p : ℝ × ℝ => (relu (a * p.1 + c * p.2 + b) - p.1) ^ 2
  have hv : Integrable v (featureLaw S) := integrable_law (by dsimp [v]; fun_prop)
  have hf : Integrable f (featureLaw S) := integrable_law (by dsimp [f, relu]; fun_prop)
  have he : Integrable e (featureLaw S) := integrable_law (by dsimp [e, relu]; fun_prop)
  have hf0 : (∫ p, f p ∂featureLaw S) = 0 := by
    unfold featureLaw
    dsimp only [f]
    rw [integral_prod_mul (fun x : ℝ => x - μ) (fun y : ℝ => relu (a * μ + c * y + b) - μ),
      coordinate_centered hS hS', zero_mul]
  have hlo : (∫ p, (1 - 2 * a) * v p - 2 * f p ∂featureLaw S) ≤
      ∫ p, e p ∂featureLaw S := by
    apply integral_mono ((hv.const_mul _).sub (hf.const_mul _)) he
    intro p
    have h := centered_relu_bound p.1 μ a (c * p.2 + b) ha
    rw [show a * p.1 + (c * p.2 + b) = a * p.1 + c * p.2 + b by ring,
      show a * μ + (c * p.2 + b) = a * μ + c * p.2 + b by ring] at h
    dsimp [v, f, e]
    nlinarith only [h, sq_nonneg (relu (a * p.1 + c * p.2 + b) - μ)]
  rw [integral_sub (hv.const_mul _) (hf.const_mul _), integral_const_mul,
    integral_const_mul, hf0, law_variance hS hS'] at hlo
  change _ ≤ rowRisk S a c b at hlo
  nlinarith only [hlo]

private theorem rowRisk_nonneg (S a c b : ℝ) : 0 ≤ rowRisk S a c b := by
  change 0 ≤ ∫ p : ℝ × ℝ, (relu (a * p.1 + c * p.2 + b) - p.1) ^ 2 ∂featureLaw S
  exact integral_nonneg fun _ => sq_nonneg _

private theorem identity_row_of_zero_risk {S a b : ℝ} (hS : 0 ≤ S) (hS' : S < 1)
    (hzero : rowRisk S a 0 b = 0) : a = 1 ∧ b = 0 := by
  let f := fun x : ℝ => (relu (a * x + b) - x) ^ 2
  have hf : Continuous f := by dsimp [f, relu]; fun_prop
  let := coordinate_probability hS hS'.le
  have h : (∫ x, f x ∂coordinateLaw S) = 0 := by
    change (∫ p : ℝ × ℝ, (relu (a * p.1 + 0 * p.2 + b) - p.1) ^ 2 ∂featureLaw S) = 0 at hzero
    simp only [zero_mul, add_zero] at hzero
    unfold featureLaw at hzero
    have hmass : (coordinateLaw S).real univ = 1 := by simp [measureReal_def]
    rw [integral_fun_fst f, hmass, one_smul] at hzero
    exact hzero
  rw [coordinate_integral hS hS'.le hf] at h
  have hI : (∫ x in 0..1, f x) = 0 := by
    have h₀ := intervalIntegral.integral_nonneg (μ := volume) (show (0 : ℝ) ≤ 1 by norm_num)
      (fun x _ => sq_nonneg (relu (a * x + b) - x))
    have h₁ := mul_nonneg hS (sq_nonneg (relu (a * 0 + b) - 0))
    by_contra H
    have hp := mul_pos (sub_pos.mpr hS') (lt_of_le_of_ne h₀ (Ne.symm H))
    change S * f 0 + (1 - S) * (∫ x in 0..1, f x) = 0 at h
    linarith only [h, h₁, hp]
  have hEq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : f x = 0 := by
    by_contra H
    have hpos : 0 < f x := lt_of_le_of_ne (sq_nonneg _) (Ne.symm H)
    have hI' := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (show (0 : ℝ) < 1 by norm_num) (continuous_const.continuousOn (f := fun _ : ℝ => (0 : ℝ)))
      hf.continuousOn (fun y _ => sq_nonneg (relu (a * y + b) - y)) ⟨x, hx, hpos⟩
    simp [hI] at hI'
  have heval {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : 0 < x) : a * x + b = x := by
    have hy : relu (a * x + b) = x := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (hEq hx))
    rw [relu] at hy
    by_cases H : 0 ≤ a * x + b
    · simpa [max_eq_right H] using hy
    · rw [max_eq_left (le_of_not_ge H)] at hy
      linarith
  have h₁ := heval (x := 1 / 2) (by norm_num) (by norm_num)
  have h₂ := heval (x := 1) (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

private theorem pure_of_penalized_le_variance {w₁ w₂ b₁ b₂ : ℝ}
    (h : objective (1 / 100) 1 1 w₁ w₂ b₁ b₂ ≤ variance (1 / 100)) :
    w₁ = 0 ∨ w₂ = 0 := by
  let S : ℝ := 1 / 100
  have hS : 0 ≤ S := by norm_num [S]
  have hS' : S ≤ 1 := by norm_num [S]
  have hv : variance S = 3399 / 40000 := by norm_num [variance, S]
  let L₁ := rowRisk S (w₁ ^ 2) (w₁ * w₂) b₁
  let L₂ := rowRisk S (w₂ ^ 2) (w₁ * w₂) b₂
  have h₁ := rowRisk_ge_variance hS hS' (sq_nonneg w₁) (w₁ * w₂) b₁
  have h₂ := rowRisk_ge_variance hS hS' (sq_nonneg w₂) (w₁ * w₂) b₂
  change _ ≤ L₁ at h₁
  change _ ≤ L₂ at h₂
  have h₁' : 0 ≤ L₁ := rowRisk_nonneg _ _ _ _
  have h₂' : 0 ≤ L₂ := rowRisk_nonneg _ _ _ _
  have hpre : L₁ + L₂ + 2 * w₁ ^ 2 * w₂ ^ 2 ≤ variance S := by
    change L₁ + 1 * L₂ + 2 * 1 * (w₁ * w₂) ^ 2 ≤ variance S at h
    nlinarith only [h]
  have hA : 1 / 2 ≤ w₁ ^ 2 + w₂ ^ 2 := by
    rw [hv] at h₁ h₂ hpre
    nlinarith only [h₁, h₂, hpre, mul_nonneg (sq_nonneg w₁) (sq_nonneg w₂)]
  rcases le_total (w₁ ^ 2) (w₂ ^ 2) with hm | hm
  · left
    by_contra H
    have hW : 0 < w₂ ^ 2 - variance S := by rw [hv]; linarith only [hA, hm]
    nlinarith only [h₁, h₂', hpre, mul_pos (sq_pos_of_ne_zero H) hW]
  · right
    by_contra H
    have hW : 0 < w₁ ^ 2 - variance S := by rw [hv]; linarith only [hA, hm]
    nlinarith only [h₂, h₁', hpre, mul_pos (sq_pos_of_ne_zero H) hW]

/-- All global minimizers at the witness penalty are pure storage, including
the decoded unit scale and the two biases. -/
theorem penalized_training_pure {w₁ w₂ b₁ b₂ : ℝ}
    (h : GloballyMinimizes (1 / 100) 1 1 w₁ w₂ b₁ b₂) :
    (w₁ ^ 2 = 1 ∧ w₂ = 0 ∧ b₁ = 0 ∧ b₂ = 99 / 200) ∨
      (w₁ = 0 ∧ w₂ ^ 2 = 1 ∧ b₁ = 99 / 200 ∧ b₂ = 0) := by
  let S : ℝ := 1 / 100
  have hS : 0 ≤ S := by norm_num [S]
  have hS' : S < 1 := by norm_num [S]
  have htrial := (O51Global.pure_objectives hS hS'.le 1 1).1
  have hbnd : objective S 1 1 w₁ w₂ b₁ b₂ ≤ variance S := by
    change GloballyMinimizes S 1 1 w₁ w₂ b₁ b₂ at h
    have H := h 1 0 0 ((1 - S) / 2)
    rw [htrial, one_mul] at H
    exact H
  have hzero := pure_of_penalized_le_variance hbnd
  have hmean : (1 - S) / 2 = 99 / 200 := by norm_num [S]
  have hbias (b : ℝ) (h : (relu b - 99 / 200) ^ 2 = 0) : b = 99 / 200 := by
    have h' : relu b = 99 / 200 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
    rw [relu] at h'
    by_cases hb : 0 ≤ b
    · simpa [max_eq_right hb] using h'
    · rw [max_eq_left (le_of_not_ge hb)] at h'
      norm_num at h'
  rcases hzero with rfl | rfl
  · right
    simp only [objective, zero_pow (by decide : 2 ≠ 0), zero_mul, one_mul, mul_zero, add_zero] at hbnd
    rw [O51Global.dropped_row_risk hS hS'.le, hmean] at hbnd
    have hn := rowRisk_nonneg S (w₂ ^ 2) 0 b₂
    have hr : rowRisk S (w₂ ^ 2) 0 b₂ = 0 := by nlinarith only [hbnd, hn, sq_nonneg (relu b₁ - 99 / 200)]
    have H := identity_row_of_zero_risk hS hS' hr
    exact ⟨rfl, H.1, hbias b₁ (by nlinarith only [hbnd, hn, sq_nonneg (relu b₁ - 99 / 200)]), H.2⟩
  · left
    simp only [objective, zero_pow (by decide : 2 ≠ 0), one_mul, mul_zero, add_zero] at hbnd
    rw [O51Global.dropped_row_risk hS hS'.le, hmean] at hbnd
    have hn := rowRisk_nonneg S (w₁ ^ 2) 0 b₁
    have hr : rowRisk S (w₁ ^ 2) 0 b₁ = 0 := by nlinarith only [hbnd, hn, sq_nonneg (relu b₂ - 99 / 200)]
    have H := identity_row_of_zero_risk hS hS' hr
    exact ⟨H.1, rfl, H.2, hbias b₂ (by nlinarith only [hbnd, hn, sq_nonneg (relu b₂ - 99 / 200)])⟩

/-- The penalized argmin is nonempty, with the claimed pure witness. -/
theorem penalized_training_attains :
    GloballyMinimizes (1 / 100) 1 1 1 0 0 (99 / 200) := by
  intro w₁ w₂ b₁ b₂
  let S : ℝ := 1 / 100
  have hS : 0 ≤ S := by norm_num [S]
  have hS' : S ≤ 1 := by norm_num [S]
  have hmean : (1 - S) / 2 = 99 / 200 := by norm_num [S]
  have htrial := (O51Global.pure_objectives hS hS' 1 1).1
  rw [hmean, one_mul] at htrial
  rw [htrial]
  by_contra! hl
  have hpure := pure_of_penalized_le_variance hl.le
  have h := O51Global.lower_bound_pure_objective hS hS' (show (0 : ℝ) ≤ 1 by norm_num) 1 w₁ w₂ b₁ b₂ hpure
  simp at h
  exact (not_lt_of_ge h) hl


private theorem affine_projection_risk {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    (∫ p : ℝ × ℝ,
      (9 / 25 * p.1 + 12 / 25 * p.2 + 4 / 25 * inputMean S - p.1) ^ 2 +
      (12 / 25 * p.1 + 16 / 25 * p.2 - 3 / 25 * inputMean S - p.2) ^ 2
      ∂featureLaw S) = variance S := by
  let μ := inputMean S
  let f : ℝ × ℝ → ℝ := fun p => (p.1 - μ) ^ 2
  let g : ℝ × ℝ → ℝ := fun p => (p.2 - μ) ^ 2
  let k : ℝ × ℝ → ℝ := fun p => (p.1 - μ) * (p.2 - μ)
  let := coordinate_probability hS hS'
  have hmass : (coordinateLaw S).real univ = 1 := by simp [measureReal_def]
  have hf : Integrable f (featureLaw S) := integrable_law (by dsimp [f]; fun_prop)
  have hg : Integrable g (featureLaw S) := integrable_law (by dsimp [g]; fun_prop)
  have hk : Integrable k (featureLaw S) := integrable_law (by dsimp [k]; fun_prop)
  have hf' : (∫ p, f p ∂featureLaw S) = variance S := law_variance hS hS'
  have hg' : (∫ p, g p ∂featureLaw S) = variance S := by
    rw [← hf']
    unfold featureLaw
    simp only [f, g]
    rw [integral_fun_fst (fun x : ℝ => (x - μ) ^ 2),
      integral_fun_snd (fun y : ℝ => (y - μ) ^ 2)]
  have hk' : (∫ p, k p ∂featureLaw S) = 0 := by
    unfold featureLaw
    dsimp [k]
    rw [integral_prod_mul (fun x : ℝ => x - μ) (fun y : ℝ => y - μ),
      coordinate_centered hS hS', zero_mul]
  calc
    _ = ∫ p, (16 / 25 : ℝ) * f p + 9 / 25 * g p - 24 / 25 * k p ∂featureLaw S := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by dsimp only [f, g, k, μ]; ring
    _ = _ := by
      have hsub := integral_sub ((hf.const_mul (16 / 25 : ℝ)).add (hg.const_mul (9 / 25 : ℝ)))
        (hk.const_mul (24 / 25 : ℝ))
      simp only [Pi.add_apply] at hsub
      rw [hsub, integral_add (hf.const_mul _) (hg.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, hf', hg', hk']
      ring

private theorem relu_sq_error_le {t y : ℝ} (ht : 0 ≤ t) : (relu y - t) ^ 2 ≤ (y - t) ^ 2 := by
  by_cases hy : 0 ≤ y
  · simp [relu, max_eq_right hy]
  · rw [relu, max_eq_left (le_of_not_ge hy)]
    nlinarith only [sq_nonneg y, mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hy) ht]

private theorem atom_pair_positive {S : ℝ} (hS : 0 < S) :
    0 < featureLaw S ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) := by
  have hx : 0 < coordinateLaw S ({0} : Set ℝ) := by
    unfold coordinateLaw
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (by simp : (0 : ℝ) ∈ ({0} : Set ℝ)), mul_one]
    exact (ENNReal.ofReal_pos.mpr hS).trans_le le_self_add
  rw [← singleton_prod_singleton, featureLaw, Measure.prod_prod]
  exact ENNReal.mul_pos hx.ne' hx.ne'

/-- Rectification strictly improves the centered rank-one projection, due
to the all-zero atom. This calculation uses the original physical law. -/
theorem mixed_projection_beats_variance {S : ℝ} (hS : 0 < S) (hS' : S < 1) :
    objective S 1 0 (3 / 5) (4 / 5) (4 / 25 * inputMean S) (-3 / 25 * inputMean S) <
      variance S := by
  let F : ℝ × ℝ → ℝ := fun p => 9 / 25 * p.1 + 12 / 25 * p.2 + 4 / 25 * inputMean S
  let G : ℝ × ℝ → ℝ := fun p => 12 / 25 * p.1 + 16 / 25 * p.2 - 3 / 25 * inputMean S
  let U : ℝ × ℝ → ℝ := fun p => (F p - p.1) ^ 2 + (G p - p.2) ^ 2
  let V : ℝ × ℝ → ℝ := fun p => (relu (F p) - p.1) ^ 2 + (relu (G p) - p.2) ^ 2
  have hu : Integrable U (featureLaw S) := integrable_law (by dsimp [U, F, G]; fun_prop)
  have hv : Integrable V (featureLaw S) := integrable_law (by dsimp [V, F, G, relu]; fun_prop)
  have hobj : objective S 1 0 (3 / 5) (4 / 5) (4 / 25 * inputMean S) (-3 / 25 * inputMean S) =
      ∫ p, V p ∂featureLaw S := by
    rw [objective_eq_joint_integral]
    simp only [one_mul, mul_zero, zero_mul, add_zero]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      dsimp only [V, F, G]
      norm_num [sub_eq_add_neg]
  have hmu : 0 < inputMean S := by unfold inputMean; linarith
  have hlt : V (0, 0) < U (0, 0) := by
    dsimp [V, U, F, G, relu]
    simp only [mul_zero, zero_add, sub_zero, zero_sub]
    rw [max_eq_right (by positivity : 0 ≤ 4 / 25 * inputMean S),
      max_eq_left (by nlinarith only [hmu] : -(3 / 25 * inputMean S) ≤ 0)]
    have hs : 0 < (3 / 25 * inputMean S) ^ 2 := by positivity
    nlinarith only [hs]
  have hsupport : ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) ⊆ Function.support (U - V) := by
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst p
    exact Function.mem_support.mpr (sub_ne_zero.mpr hlt.ne')
  have h_nonneg : 0 ≤ᵐ[featureLaw S] U - V := by
    filter_upwards [law_ae_unit S] with p hp
    exact sub_nonneg.mpr (add_le_add (relu_sq_error_le hp.1.1) (relu_sq_error_le hp.2.1))
  have hpositive := (integral_pos_iff_support_of_nonneg_ae h_nonneg (hu.sub hv)).2
    ((atom_pair_positive hS).trans_le (measure_mono hsupport))
  change 0 < (∫ p, U p - V p ∂featureLaw S) at hpositive
  rw [integral_sub hu hv] at hpositive
  have hu' : (∫ p, U p ∂featureLaw S) = variance S := affine_projection_risk hS.le hS'.le
  rw [hu'] at hpositive
  rw [hobj]
  linarith only [hpositive]

/-- Each unpenalized global optimizer has both columns nonzero. -/
theorem unpenalized_training_both_columns {w₁ w₂ b₁ b₂ : ℝ}
    (h : GloballyMinimizes (1 / 100) 1 0 w₁ w₂ b₁ b₂) : w₁ ≠ 0 ∧ w₂ ≠ 0 := by
  let S : ℝ := 1 / 100
  have hS : 0 < S := by norm_num [S]
  have hS' : S < 1 := by norm_num [S]
  have hlt := (h (3 / 5) (4 / 5) (4 / 25 * inputMean S) (-3 / 25 * inputMean S)).trans_lt
    (mixed_projection_beats_variance hS hS')
  constructor <;> intro H
  · have hh := O51Global.lower_bound_pure_objective hS.le hS'.le
      (show (0 : ℝ) ≤ 1 by norm_num) 0 w₁ w₂ b₁ b₂ (Or.inl H)
    simp at hh
    exact hh.not_gt hlt
  · have hh := O51Global.lower_bound_pure_objective hS.le hS'.le
      (show (0 : ℝ) ≤ 1 by norm_num) 0 w₁ w₂ b₁ b₂ (Or.inr H)
    simp at hh
    exact hh.not_gt hlt


open Finset in
private def signedAlignment {ι : Type*} [Fintype ι] (D : ι → ℝ) (s : ℝ) : ℝ :=
  (insert 0 (Finset.univ.image fun i => s * D i)).max' ⟨0, mem_insert_self _ _⟩

open Finset in
private theorem signedAlignment_spec {ι : Type*} [Fintype ι] (D : ι → ℝ) (s : ℝ) :
    0 ≤ signedAlignment D s ∧ (∀ i, s * D i ≤ signedAlignment D s) ∧
      (signedAlignment D s = 0 ∨ ∃ i, s * D i = signedAlignment D s) := by
  unfold signedAlignment
  refine ⟨le_max' _ _ (mem_insert_self _ _), fun i => le_max' _ _ (mem_insert_of_mem ?_), ?_⟩
  · exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
  · have H := max'_mem (insert 0 (Finset.univ.image fun i => s * D i)) ⟨0, mem_insert_self _ _⟩
    rcases mem_insert.mp H with h | h
    · exact Or.inl h
    · obtain ⟨i, _, hi⟩ := mem_image.mp h
      exact Or.inr ⟨i, hi⟩

/-- The optimal gain is the largest reduction of penalized squared error over
nonnegative codes. The scalar formula below proves attainment as well. -/
def scalarDictionaryGain {ι : Type*} [Fintype ι] (τ : ℝ) (D : ι → ℝ) (h : ℝ) : ℝ :=
  sSup {g | ∃ z : ι → ℝ, (∀ i, 0 ≤ z i) ∧ O45.scalarCodeGain τ D h z = g}

private def oneSidedGain (τ r x : ℝ) : ℝ :=
  if r = 0 then 0 else (max 0 (x - τ / r)) ^ 2

open Finset in
private theorem scalarGain_signed_formula {ι : Type*} [Fintype ι]
    {τ s x : ℝ} {D : ι → ℝ} (hτ : 0 ≤ τ) (hs : s ^ 2 = 1) (hx : 0 ≤ x) :
    scalarDictionaryGain τ D (s * x) = oneSidedGain τ (signedAlignment D s) x := by
  classical
  let r := signedAlignment D s
  obtain ⟨hr, hD, hmem⟩ := signedAlignment_spec D s
  change 0 ≤ r at hr
  change ∀ i, s * D i ≤ r at hD
  change r = 0 ∨ ∃ i, s * D i = r at hmem
  let p := fun z : ι → ℝ => ∑ i, z i * (s * D i)
  have hexpand (z : ι → ℝ) : O45.scalarCodeGain τ D (s * x) z =
      2 * x * p z - p z ^ 2 - 2 * τ * ∑ i, z i := by
    have hP : p z = s * ∑ i, z i * D i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    unfold O45.scalarCodeGain
    rw [hP, mul_pow, hs, one_mul]
    ring
  have hbound (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) : p z ≤ r * ∑ i, z i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [mul_comm r]
      exact mul_le_mul_of_nonneg_left (hD i) (hz i)
  apply IsGreatest.csSup_eq
  change IsGreatest _ (oneSidedGain τ r x)
  by_cases hr0 : r = 0
  · rw [oneSidedGain, ite_eq_left hr0]
    refine ⟨⟨fun _ => 0, fun _ => le_rfl, by simp [O45.scalarCodeGain]⟩, ?_⟩
    rintro g ⟨z, hz, rfl⟩
    have hP : p z ≤ 0 := by simpa [hr0] using hbound z hz
    rw [hexpand]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hx hP, sq_nonneg (p z),
      mul_nonneg hτ (sum_nonneg (s := Finset.univ) fun i _ => hz i)]
  · have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    rw [oneSidedGain, ite_eq_right hr0]
    obtain ⟨i, hi⟩ := hmem.resolve_left hr0
    let t := max 0 (x - τ / r)
    have ht : 0 ≤ t := le_max_left _ _
    let z : ι → ℝ := fun j => if j = i then t / r else 0
    have hpZ : p z = t := by
      simp [p, z, ite_mul, hi, div_mul_cancel₀ _ hr0]
    have hsumZ : ∑ j, z j = t / r := by simp [z]
    have hvalue : O45.scalarCodeGain τ D (s * x) z = t ^ 2 := by
      calc
        _ = MAIS.Planar.coefficientGain (x - τ / r) t := by
          rw [hexpand, hpZ, hsumZ]
          unfold MAIS.Planar.coefficientGain
          ring
        _ = _ := (MAIS.Planar.coefficientGain_max (x - τ / r)).2
    refine ⟨⟨z, fun j => by by_cases H : j = i <;> simp [z, H, div_nonneg ht hr], hvalue⟩, ?_⟩
    rintro g ⟨w, hw, rfl⟩
    rw [hexpand]
    by_cases hp : 0 ≤ p w
    · have hp' : p w / r ≤ ∑ j, w j := by
        apply (div_le_iff₀ hr').2
        simpa only [mul_comm] using hbound w hw
      have hpen := mul_le_mul_of_nonneg_left hp' hτ
      calc
        _ ≤ MAIS.Planar.coefficientGain (x - τ / r) (p w) := by
          unfold MAIS.Planar.coefficientGain
          simp only [div_eq_mul_inv] at hpen ⊢
          nlinarith only [hpen]
        _ ≤ _ := (MAIS.Planar.coefficientGain_max _).1 _ hp
    · have hh : 2 * x * p w - p w ^ 2 - 2 * τ * ∑ j, w j ≤ 0 := by
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos hx (le_of_not_ge hp), sq_nonneg (p w),
          mul_nonneg hτ (sum_nonneg (s := Finset.univ) fun j _ => hw j)]
      exact hh.trans (sq_nonneg _)

/-- Expected scalar gain when the trained activation is S-sparse and has
unit magnitude and fixed sign on the nonzero column. -/
def pureDictionaryObjective {ι : Type*} [Fintype ι] (S τ s : ℝ) (D : ι → ℝ) : ℝ :=
  ∫ x, scalarDictionaryGain τ D (s * x) ∂coordinateLaw S

private theorem pureDictionaryObjective_formula {ι : Type*} [Fintype ι]
    {S τ s : ℝ} {D : ι → ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (hτ : 0 ≤ τ) (hs : s ^ 2 = 1) :
    pureDictionaryObjective S τ s D =
      (1 - S) * ∫ x in 0..1, oneSidedGain τ (signedAlignment D s) x := by
  let r := signedAlignment D s
  have hr : 0 ≤ r := (signedAlignment_spec D s).1
  have hzero : oneSidedGain τ r 0 = 0 := by
    unfold oneSidedGain
    split_ifs with H
    · rfl
    · rw [max_eq_left (sub_nonpos.mpr (div_nonneg hτ hr))]
      norm_num
  have hcont : Continuous (oneSidedGain τ r) := by
    unfold oneSidedGain
    by_cases H : r = 0
    · simpa only [ite_eq_left H] using continuous_const (y := (0 : ℝ))
    · simp only [ite_eq_right H]
      fun_prop
  calc
    _ = ∫ x, oneSidedGain τ r x ∂coordinateLaw S := by
      apply integral_congr_ae
      filter_upwards [coordinate_ae_unit S] with x hx
      exact scalarGain_signed_formula hτ hs hx.1
    _ = _ := by rw [coordinate_integral hS hS' hcont, hzero, mul_zero, zero_add]

private theorem sign_mul_self {s : ℝ} (hs : s ^ 2 = 1) : s * s = 1 := by
  simpa [pow_two] using hs

private theorem sign_mul_le_one {s a : ℝ} (hs : s ^ 2 = 1) (ha : |a| ≤ 1) : s * a ≤ 1 := by
  have hsign : |s| = 1 := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hs : s ^ 2 = (1 : ℝ) ^ 2)) with rfl | rfl
    · simp
    · norm_num
  calc
    s * a ≤ |s * a| := le_abs_self _
    _ = |a| := by rw [abs_mul, hsign, one_mul]
    _ ≤ 1 := ha

private theorem alignment_lt_one {ι : Type*} [Fintype ι] {D : ι → ℝ} {s : ℝ}
    (hs : s ^ 2 = 1) (hD : ∀ i, |D i| ≤ 1) (hmiss : ∀ i, D i ≠ s) :
    signedAlignment D s < 1 := by
  obtain ⟨_, _, h⟩ := signedAlignment_spec D s
  rcases h with h | ⟨i, h⟩
  · rw [h]
    norm_num
  · rw [← h]
    apply lt_of_le_of_ne (sign_mul_le_one hs (hD i))
    intro H
    have hi : D i = s := by
      calc
        D i = (s * s) * D i := by rw [sign_mul_self hs, one_mul]
        _ = s * (s * D i) := by ring
        _ = s := by rw [H, mul_one]
    exact hmiss i hi

private theorem oneSidedGain_strict_integral {τ r : ℝ} (hτ : 0 < τ) (hτ' : τ < 1)
    (hr : 0 ≤ r) (hr' : r < 1) :
    (∫ x in 0..1, oneSidedGain τ r x) < ∫ x in 0..1, oneSidedGain τ 1 x := by
  have h1 : oneSidedGain τ 1 = fun x => (max 0 (x - τ)) ^ 2 := by
    ext x
    simp [oneSidedGain]
  rw [h1]
  by_cases hr0 : r = 0
  · simp only [oneSidedGain, ite_eq_left hr0]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num)
      (continuous_const.continuousOn (f := fun _ : ℝ => (0 : ℝ))) (by fun_prop)
    · exact fun x _ => sq_nonneg _
    · exact ⟨1, by norm_num, by rw [max_eq_right (sub_nonneg.mpr hτ'.le)]; exact pow_pos (sub_pos.mpr hτ') _⟩
  · have hrpos := lt_of_le_of_ne hr (Ne.symm hr0)
    have hmargin : τ < τ / r := (lt_div_iff₀ hrpos).2
      (by simpa using mul_lt_mul_of_pos_left hr' hτ)
    simp only [oneSidedGain, ite_eq_right hr0]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num) (by fun_prop) (by fun_prop)
    · intro x _
      exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max_left 0 (sub_le_sub_left hmargin.le x)) 2
    · refine ⟨1, by norm_num, ?_⟩
      apply pow_lt_pow_left₀ _ (le_max_left _ _) (by decide : 2 ≠ 0)
      rw [max_eq_right (sub_nonneg.mpr hτ'.le)]
      exact max_lt (sub_pos.mpr hτ') (sub_lt_sub_left hmargin 1)

/-- Every population-optimal interpreter of a pure unit column must contain
that column itself, at every nonempty finite interpreter width. -/
theorem pure_dictionary_contains_trained_sign {ι : Type*} [Fintype ι] [Nonempty ι]
    {S τ s : ℝ} {D : ι → ℝ} (hS : 0 ≤ S) (hS' : S < 1)
    (hτ : 0 < τ) (hτ' : τ < 1) (hs : s ^ 2 = 1) (hD : ∀ i, |D i| ≤ 1)
    (hopt : ∀ E : ι → ℝ, (∀ i, |E i| ≤ 1) →
      pureDictionaryObjective S τ s E ≤ pureDictionaryObjective S τ s D) :
    ∃ i, D i = s := by
  by_contra! hmiss
  let E : ι → ℝ := fun _ => s
  have hE (i : ι) : |E i| ≤ 1 := by
    change |s| ≤ 1
    nlinarith only [sq_abs s, hs, abs_nonneg s, sq_nonneg (|s| - 1)]
  have h := hopt E hE
  have hEin : signedAlignment E s = 1 := by
    obtain ⟨_, hd, hm⟩ := signedAlignment_spec E s
    let i := Classical.choice (inferInstance : Nonempty ι)
    have H := hd i
    change s * s ≤ _ at H
    rw [sign_mul_self hs] at H
    rcases hm with h0 | ⟨j, hj⟩
    · rw [h0] at H
      norm_num at H
    · rw [← hj]
      exact sign_mul_self hs
  rw [pureDictionaryObjective_formula hS hS'.le hτ.le hs,
    pureDictionaryObjective_formula hS hS'.le hτ.le hs, hEin] at h
  have hlt := oneSidedGain_strict_integral hτ hτ' (signedAlignment_spec D s).1
    (alignment_lt_one hs hD hmiss)
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left hlt (sub_pos.mpr hS'))


private theorem integral_sq_affine (l u a b : ℝ) :
    (∫ x in l..u, (a * x + b) ^ 2) =
      a ^ 2 * (u ^ 3 - l ^ 3) / 3 + a * b * (u ^ 2 - l ^ 2) + b ^ 2 * (u - l) := by
  have h : (fun x : ℝ => (a * x + b) ^ 2) =
      (fun x => a ^ 2 * x ^ 2 + 2 * a * b * x + b ^ 2) := by
    funext x
    ring
  rw [h, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

def nuisanceLowerBound (c x : ℝ) : ℝ :=
  if c ≤ 2 * x then c ^ 2 / 12 else x ^ 2 - 4 * x ^ 3 / (3 * c)

private theorem nuisanceBound_le_full {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    nuisanceLowerBound c x ≤ c ^ 2 / 12 := by
  unfold nuisanceLowerBound
  split_ifs with h
  · exact le_rfl
  · have hpow := mul_nonneg (sq_nonneg (c - 2 * x)) (show 0 ≤ c + 4 * x by linarith)
    have H : c ^ 2 / 12 - (x ^ 2 - 4 * x ^ 3 / (3 * c)) =
        (c - 2 * x) ^ 2 * (c + 4 * x) / (12 * c) := by field_simp; ring
    exact sub_nonneg.mp (H ▸ div_nonneg hpow (by positivity))

private theorem nuisanceBound_le_inactive {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    nuisanceLowerBound c x ≤ x ^ 2 := by
  unfold nuisanceLowerBound
  split_ifs with h
  · have H := pow_le_pow_left₀ hc.le h 2
    nlinarith only [H, sq_nonneg x]
  · exact sub_le_self _ (by positivity)

private theorem nuisance_partial_ge {c x a : ℝ} (hc : 0 < c) (hx : 0 ≤ x)
    (ha : 0 ≤ a) (hac : a ≤ c) :
    nuisanceLowerBound c x ≤ x ^ 2 + (a ^ 3 / 3 - x * a ^ 2) / c := by
  unfold nuisanceLowerBound
  split_ifs with h
  · have H : 0 ≤ (c - a) * (3 * (x - c / 2) * (a + c) +
        (c - a) * (a + c / 2)) := by
      exact mul_nonneg (sub_nonneg.mpr hac) (by
        exact add_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (add_nonneg ha hc.le))
          (mul_nonneg (sub_nonneg.mpr hac) (add_nonneg ha (by positivity))))
    have H' : c ^ 3 / 3 - x * c ^ 2 ≤ a ^ 3 / 3 - x * a ^ 2 := by nlinarith only [H]
    have hcomp :
        x ^ 2 + (c ^ 3 / 3 - x * c ^ 2) / c = (x - c / 2) ^ 2 + c ^ 2 / 12 := by
      field_simp
      ring
    calc
      _ ≤ (x - c / 2) ^ 2 + c ^ 2 / 12 := by nlinarith only [sq_nonneg (x - c / 2)]
      _ = _ := hcomp.symm
      _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right H' hc.le) _
  · have H := mul_nonneg (sq_nonneg (a - 2 * x)) (show 0 ≤ a + x by linarith)
    have hcomp : -(4 * x ^ 3 / 3) ≤ a ^ 3 / 3 - x * a ^ 2 := by nlinarith only [H]
    rw [sub_eq_add_neg, ← neg_div, ← div_div]
    simpa only [neg_div] using add_le_add_right (div_le_div_of_nonneg_right hcomp hc.le) (x ^ 2)

/-- A uniform nuisance of positive width incurs a conditional row risk
bounded by the two closed expressions in the transfer argument. -/
theorem uniform_nuisance_row_lower {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (z : ℝ) :
    nuisanceLowerBound c x ≤ ∫ y in 0..1, (relu (c * y + z) - x) ^ 2 := by
  by_cases hactive : 0 ≤ z
  · calc
      _ ≤ c ^ 2 / 12 := nuisanceBound_le_full hc hx
      _ ≤ (x - z - c / 2) ^ 2 + c ^ 2 / 12 := by nlinarith only [sq_nonneg (x - z - c / 2)]
      _ = ∫ y in 0..1, (c * y + (z - x)) ^ 2 := by
        rw [integral_sq_affine]
        norm_num
        ring
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le zero_le_one] at hy
        dsimp only
        rw [relu, max_eq_right (add_nonneg (mul_nonneg hc.le hy.1) hactive)]
        ring
  by_cases hinactive : z ≤ -c
  · calc
      _ ≤ x ^ 2 := nuisanceBound_le_inactive hc hx
      _ = ∫ _ in (0 : ℝ)..1, x ^ 2 := by simp
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le zero_le_one] at hy
        dsimp only
        have hz : c * y + z ≤ 0 := by linarith only [hinactive, mul_le_of_le_one_right hc.le hy.2]
        rw [relu, max_eq_left hz]
        ring
  let t := -z / c
  have ht₁ : 0 ≤ t := div_nonneg (neg_nonneg.mpr (le_of_not_ge hactive)) hc.le
  have ht₂ : t ≤ 1 := (div_le_iff₀ hc).mpr (by linarith only [lt_of_not_ge hinactive])
  have ht : c * t = -z := by dsimp only [t]; rw [mul_comm, div_mul_cancel₀ _ hc.ne']
  let f := fun y => (relu (c * y + z) - x) ^ 2
  have hf : Continuous f := by dsimp [f, relu]; fun_prop
  have hl : (∫ y in 0..t, f y) = t * x ^ 2 := by
    trans ∫ _ in 0..t, x ^ 2
    · apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le ht₁] at hy
      dsimp only [f]
      have h : c * y + z ≤ 0 := by linarith only [ht, mul_le_mul_of_nonneg_left hy.2 hc.le]
      rw [relu, max_eq_left h]
      ring
    · simp [smul_eq_mul]
  have hr : (∫ y in t..1, f y) = ∫ y in t..1, (c * y + (z - x)) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le ht₂] at hy
    dsimp only [f]
    have h : 0 ≤ c * y + z := by linarith only [ht, mul_le_mul_of_nonneg_left hy.1 hc.le]
    rw [relu, max_eq_right h]
    ring
  have hint : (∫ y in 0..1, f y) = x ^ 2 + ((c + z) ^ 3 / 3 - x * (c + z) ^ 2) / c := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 t) (hf.intervalIntegrable t 1), hl, hr, integral_sq_affine]
    dsimp only [t]
    field_simp
    ring
  change nuisanceLowerBound c x ≤ ∫ y in 0..1, f y
  rw [hint]
  exact nuisance_partial_ge hc hx (by linarith only [lt_of_not_ge hinactive])
    (by linarith only [lt_of_not_ge hactive])

private theorem nuisance_growth_mid {c x : ℝ} (hc : 9 / 10 ≤ c)
    (hx : 3 / 10 ≤ x) (hx' : x ≤ 9 / 20) :
    1 / 20 ≤ nuisanceLowerBound c x := by
  have hcp : 0 < c := by linarith
  have hxp : 0 ≤ x := by linarith
  unfold nuisanceLowerBound
  split_ifs with h
  · have H := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) hc 2
    nlinarith only [H]
  · have hden : 4 * x ^ 3 / (3 * c) ≤ (40 / 27) * x ^ 3 := by
      apply (div_le_iff₀ (show 0 < 3 * c by positivity)).2
      have H := mul_nonneg (pow_nonneg hxp 3) (show 0 ≤ c - 9 / 10 by linarith)
      nlinarith only [H]
    have hx2 := mul_nonneg hxp (show 0 ≤ 9 / 20 - x by linarith)
    have hb : 0 ≤ x + 3 / 10 - (40 / 27) * (x ^ 2 + (3 / 10) * x + 9 / 100) := by
      nlinarith only [hx2, hx']
    have H := mul_nonneg (sub_nonneg.mpr hx) hb
    nlinarith only [hden, H]

private theorem nuisance_growth_large {c x : ℝ} (hc : 9 / 10 ≤ c) (hx : 9 / 20 ≤ x) :
    27 / 400 ≤ nuisanceLowerBound c x := by
  have hcp : 0 < c := by linarith
  have hxp : 0 ≤ x := by linarith
  unfold nuisanceLowerBound
  split_ifs with h
  · have H := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) hc 2
    nlinarith only [H]
  · have hden : 4 * x ^ 3 / (3 * c) ≤ (2 / 3) * x ^ 2 := by
      apply (div_le_iff₀ (show 0 < 3 * c by positivity)).2
      have H := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (le_of_not_ge h))
      nlinarith only [H]
    have H := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 20) hx 2
    nlinarith only [hden, H]

private theorem uniform_nuisance_signed {c x : ℝ} (hc : 9 / 10 ≤ |c|) (hx : 0 ≤ x)
    (z : ℝ) :
    nuisanceLowerBound |c| x ≤ ∫ y in 0..1, (relu (c * y + z) - x) ^ 2 := by
  rcases le_total 0 c with H | H
  · rw [abs_of_nonneg H] at hc ⊢
    exact uniform_nuisance_row_lower (by linarith) hx z
  · rw [abs_of_nonpos H] at hc ⊢
    have h := uniform_nuisance_row_lower (c := -c) (by linarith) hx (c + z)
    refine h.trans_eq ?_
    have he : (fun y : ℝ => (relu (-c * y + (c + z)) - x) ^ 2) =
        fun y => (relu (c * (1 - y) + z) - x) ^ 2 := by
      funext y
      rw [show -c * y + (c + z) = c * (1 - y) + z by ring]
    rw [he, intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (f := fun y : ℝ => (relu (c * y + z) - x) ^ 2) 1]
    norm_num


private theorem uniform_square_row_lower {a c b : ℝ} (hc : 9 / 10 ≤ |c|) :
    357 / 8000 ≤ ∫ x in 0..1, ∫ y in 0..1, (relu (a * x + c * y + b) - x) ^ 2 := by
  let f := fun x => ∫ y in (0 : ℝ)..1, (relu (a * x + c * y + b) - x) ^ 2
  have hf : Continuous f := by
    unfold f
    simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    unfold Function.uncurry relu
    fun_prop
  have hn : 0 ≤ ∫ x in 0..(3 / 10), f x := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x _
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hbound {x : ℝ} (hx : 0 ≤ x) : nuisanceLowerBound |c| x ≤ f x := by
    apply (uniform_nuisance_signed hc hx (a * x + b)).trans_eq
    apply intervalIntegral.integral_congr
    intro y _
    change (relu (c * y + (a * x + b)) - x) ^ 2 = (relu (a * x + c * y + b) - x) ^ 2
    rw [show c * y + (a * x + b) = a * x + c * y + b by ring]
  have hmid : 3 / 400 ≤ ∫ x in (3 / 10)..(9 / 20), f x := by
    have h := intervalIntegral.integral_mono_on (μ := volume)
      (a := (3 / 10 : ℝ)) (b := 9 / 20) (by norm_num)
      (continuous_const.intervalIntegrable _ _ (u := fun _ => (1 / 20 : ℝ)))
      (hf.intervalIntegrable _ _) (fun x hx =>
        (nuisance_growth_mid hc hx.1 hx.2).trans (hbound (by linarith [hx.1])))
    norm_num [intervalIntegral.integral_const] at h
    exact h
  have hlast : 297 / 8000 ≤ ∫ x in (9 / 20)..1, f x := by
    have h := intervalIntegral.integral_mono_on (μ := volume)
      (a := (9 / 20 : ℝ)) (b := 1) (by norm_num)
      (continuous_const.intervalIntegrable _ _ (u := fun _ => (27 / 400 : ℝ)))
      (hf.intervalIntegrable _ _) (fun x hx =>
        (nuisance_growth_large hc hx.1).trans (hbound (by linarith [hx.1])))
    norm_num [intervalIntegral.integral_const] at h
    exact h
  change _ ≤ ∫ x in 0..1, f x
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 (9 / 20)) (hf.intervalIntegrable (9 / 20) 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (3 / 10)) (hf.intervalIntegrable (3 / 10) (9 / 20))]
  linarith only [hn, hmid, hlast]

/-- The two uniform components alone give a quantitative lower bound on
the original row risk for a large cross-column coefficient. -/
theorem rowRisk_large_cross_lower {S a c b : ℝ} (hS' : S ≤ 1) (hc : 9 / 10 ≤ |c|) :
    (1 - S) ^ 2 * (357 / 8000) ≤ rowRisk S a c b := by
  let q := ENNReal.ofReal (1 - S)
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let νq := q • ν
  let η := ENNReal.ofReal S • Measure.dirac (0 : ℝ)
  let f := fun p : ℝ × ℝ => (relu (a * p.1 + c * p.2 + b) - p.1) ^ 2
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 (by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  let : IsFiniteMeasure νq := Measure.smul_finite _ ENNReal.ofReal_ne_top
  let : IsFiniteMeasure η := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hμ : νq.prod νq ≤ featureLaw S := by
    change νq.prod νq ≤ (η + νq).prod (η + νq)
    rw [Measure.add_prod νq, Measure.prod_add νq, Measure.prod_add νq]
    exact (Measure.le_add_left le_rfl).trans (Measure.le_add_left le_rfl)
  have hi : Integrable f (featureLaw S) := integrable_law (by dsimp [f, relu]; fun_prop)
  have hν : Integrable f (ν.prod ν) := by
    change Integrable f ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))
    rw [Measure.prod_restrict]
    exact (by
      have hcont : Continuous f := by dsimp [f, relu]; fun_prop
      exact hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
  have he : (∫ p, f p ∂ν.prod ν) = ∫ x in 0..1, ∫ y in 0..1,
      (relu (a * x + c * y + b) - x) ^ 2 := by
    rw [integral_prod f hν]
    simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    rfl
  have hsub := integral_mono_measure hμ (Eventually.of_forall (fun p => sq_nonneg
    (relu (a * p.1 + c * p.2 + b) - p.1))) hi
  change (∫ p, f p ∂νq.prod νq) ≤ rowRisk S a c b at hsub
  rw [show νq.prod νq = q • (q • (ν.prod ν)) by
      dsimp only [νq]; rw [Measure.prod_smul_left, Measure.prod_smul_right],
    integral_smul_measure, integral_smul_measure, he] at hsub
  simp only [q, ENNReal.toReal_ofReal (sub_nonneg.mpr hS'), smul_eq_mul] at hsub
  have h := mul_le_mul_of_nonneg_left (uniform_square_row_lower (a := a) (b := b) hc) (sq_nonneg (1 - S))
  nlinarith only [hsub, h]

/-- Every unpenalized optimizer for the witness has one column of magnitude
strictly below the coding threshold 19/20. -/
theorem unpenalized_training_weak_column {w₁ w₂ b₁ b₂ : ℝ}
    (h : GloballyMinimizes (1 / 100) 1 0 w₁ w₂ b₁ b₂) :
    min |w₁| |w₂| < 19 / 20 := by
  let S : ℝ := 1 / 100
  have hS : 0 < S := by norm_num [S]
  have hS' : S < 1 := by norm_num [S]
  have hlt := (h (3 / 5) (4 / 5) (4 / 25 * inputMean S) (-3 / 25 * inputMean S)).trans_lt
    (mixed_projection_beats_variance hS hS')
  by_contra! hh
  have h₁ := hh.trans (min_le_left |w₁| |w₂|)
  have h₂ := hh.trans (min_le_right |w₁| |w₂|)
  have hcross : 9 / 10 ≤ |w₁ * w₂| := by
    rw [abs_mul]
    exact (show (9 / 10 : ℝ) ≤ 19 / 20 * (19 / 20) by norm_num).trans
      (mul_le_mul h₁ h₂ (by norm_num) (abs_nonneg _))
  have hR₁ := rowRisk_large_cross_lower (S := S) (a := w₁ ^ 2) (b := b₁) hS'.le hcross
  have hR₂ := rowRisk_large_cross_lower (S := S) (a := w₂ ^ 2) (b := b₂) hS'.le hcross
  change objective S 1 0 w₁ w₂ b₁ b₂ < variance S at hlt
  simp only [objective, one_mul, mul_zero, zero_mul, add_zero] at hlt
  norm_num [S, variance] at hR₁ hR₂ hlt
  linarith only [hR₁, hR₂, hlt]


private theorem oneSidedGain_continuous (τ r : ℝ) : Continuous (oneSidedGain τ r) := by
  unfold oneSidedGain
  by_cases H : r = 0
  · simpa only [ite_eq_left H] using continuous_const (y := (0 : ℝ))
  · simp only [ite_eq_right H]
    fun_prop

private theorem oneSidedGain_nonneg (τ r x : ℝ) : 0 ≤ oneSidedGain τ r x := by
  unfold oneSidedGain
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

private theorem oneSidedGain_zero_nonpos {τ r x : ℝ} (hτ : 0 ≤ τ) (hr : 0 ≤ r) (hx : x ≤ 0) :
    oneSidedGain τ r x = 0 := by
  unfold oneSidedGain
  split_ifs
  · rfl
  · rw [max_eq_left (sub_nonpos.mpr (hx.trans (div_nonneg hτ hr)))]
    norm_num

private theorem scalarDictionaryGain_continuous {ι : Type*} [Fintype ι] {τ : ℝ} (hτ : 0 ≤ τ)
    (D : ι → ℝ) : Continuous (scalarDictionaryGain τ D) := by
  let rpos := signedAlignment D 1
  let rneg := signedAlignment D (-1)
  have H : scalarDictionaryGain τ D = fun h =>
      max (oneSidedGain τ rpos h) (oneSidedGain τ rneg (-h)) := by
    funext h
    rcases le_total 0 h with hh | hh
    · have h₁ := scalarGain_signed_formula (D := D) (s := 1) hτ (by norm_num) hh
      rw [one_mul] at h₁
      change _ = max (oneSidedGain τ (signedAlignment D 1) h) (oneSidedGain τ (signedAlignment D (-1)) (-h))
      rw [h₁, oneSidedGain_zero_nonpos hτ (signedAlignment_spec D (-1)).1 (by linarith),
        max_eq_left (oneSidedGain_nonneg _ _ _)]
    · have h₁ := scalarGain_signed_formula (D := D) (s := -1) hτ (by norm_num) (neg_nonneg.mpr hh)
      rw [neg_one_mul, neg_neg] at h₁
      change _ = max (oneSidedGain τ (signedAlignment D 1) h) (oneSidedGain τ (signedAlignment D (-1)) (-h))
      rw [h₁, oneSidedGain_zero_nonpos hτ (signedAlignment_spec D 1).1 hh,
        max_eq_right (oneSidedGain_nonneg _ _ _)]
  rw [H]
  exact (oneSidedGain_continuous τ rpos).max ((oneSidedGain_continuous τ rneg).comp continuous_neg)

private theorem scalarDictionaryGain_le_oracle {ι : Type*} [Fintype ι] {τ h : ℝ} {D : ι → ℝ}
    (hτ : 0 ≤ τ) (hD : ∀ i, |D i| ≤ 1) :
    scalarDictionaryGain τ D h ≤ (max 0 (|h| - τ)) ^ 2 := by
  unfold scalarDictionaryGain
  apply csSup_le
  · exact ⟨0, fun _ => 0, fun _ => le_rfl, by simp [O45.scalarCodeGain]⟩
  rintro g ⟨z, hz, rfl⟩
  exact O45.scalarCodeGain_le_oracle hτ hD hz

private theorem scalarDictionaryGain_eq_oracle {ι : Type*} [Fintype ι] {τ h s : ℝ} {D : ι → ℝ}
    (hτ : 0 ≤ τ) (hD : ∀ i, |D i| ≤ 1) (i : ι) (hs : s ^ 2 = 1)
    (hi : D i = s) (hsmall : -τ ≤ s * h) :
    scalarDictionaryGain τ D h = (max 0 (|h| - τ)) ^ 2 := by
  obtain ⟨z, hz, _, hval⟩ := O45.scalar_one_atom_attains_oracle i hs hi hsmall
  apply IsGreatest.csSup_eq
  refine ⟨⟨z, hz, hval⟩, ?_⟩
  rintro g ⟨w, hw, rfl⟩
  exact O45.scalarCodeGain_le_oracle hτ hD hw

/-- Population scalar interpreter gain for the tied training weights. -/
def scalarInterpreterObjective {ι : Type*} [Fintype ι] (S τ w₁ w₂ : ℝ)
    (D : ι → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, scalarDictionaryGain τ D (w₁ * p.1 + w₂ * p.2) ∂featureLaw S

/-- A feasible scalar dictionary maximizing population gain. -/
def OptimalScalarInterpreter {ι : Type*} [Fintype ι] (S τ w₁ w₂ : ℝ)
    (D : ι → ℝ) : Prop :=
  (∀ i, |D i| ≤ 1) ∧ ∀ E : ι → ℝ, (∀ i, |E i| ≤ 1) →
    scalarInterpreterObjective S τ w₁ w₂ E ≤ scalarInterpreterObjective S τ w₁ w₂ D

def trainedColumn (w₁ w₂ : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then w₁ else w₂

/-- Injective cap matching of exactly the nonzero learned scalar columns. -/
def ScalarRecovers {ι : Type*} (ε w₁ w₂ : ℝ) (D : ι → ℝ) : Prop :=
  ∃ f : {i : Fin 2 // trainedColumn w₁ w₂ i ≠ 0} → ι, Function.Injective f ∧
    ∀ i : {i : Fin 2 // trainedColumn w₁ w₂ i ≠ 0},
      1 - ε ≤ (trainedColumn w₁ w₂ i / |trainedColumn w₁ w₂ i|) * D (f i)

private theorem interpreter_pure_left {ι : Type*} [Fintype ι] {S : ℝ}
    (hS : 0 ≤ S) (hS' : S ≤ 1) (τ s : ℝ) (D : ι → ℝ) :
    scalarInterpreterObjective S τ s 0 D = pureDictionaryObjective S τ s D := by
  let := coordinate_probability hS hS'
  have hm : (coordinateLaw S).real univ = 1 := by simp [measureReal_def]
  simp only [scalarInterpreterObjective, pureDictionaryObjective, featureLaw, zero_mul, add_zero]
  rw [integral_fun_fst (fun x : ℝ => scalarDictionaryGain τ D (s * x)), hm, one_smul]

private theorem interpreter_pure_right {ι : Type*} [Fintype ι] {S : ℝ}
    (hS : 0 ≤ S) (hS' : S ≤ 1) (τ s : ℝ) (D : ι → ℝ) :
    scalarInterpreterObjective S τ 0 s D = pureDictionaryObjective S τ s D := by
  let := coordinate_probability hS hS'
  have hm : (coordinateLaw S).real univ = 1 := by simp [measureReal_def]
  simp only [scalarInterpreterObjective, pureDictionaryObjective, featureLaw, zero_mul, zero_add]
  rw [integral_fun_snd (fun x : ℝ => scalarDictionaryGain τ D (s * x)), hm, one_smul]

private theorem abs_eq_one_of_sq {s : ℝ} (hs : s ^ 2 = 1) : |s| = 1 := by
  nlinarith only [sq_abs s, hs, abs_nonneg s, sq_nonneg (|s| - 1)]

private theorem scalarRecovers_pure_left {ι : Type*} {s : ℝ} {D : ι → ℝ}
    (hs : s ^ 2 = 1) {j : ι} (hj : D j = s) {ε : ℝ} (hε : 0 ≤ ε) :
    ScalarRecovers ε s 0 D := by
  have h (i : {i : Fin 2 // trainedColumn s 0 i ≠ 0}) : i.val = 0 := by
    by_contra! hn
    exact i.property (by simp [trainedColumn, hn])
  refine ⟨fun _ => j, fun i i' _ => Subtype.ext ((h i).trans (h i').symm), fun i => ?_⟩
  simp only [trainedColumn, h i, ite_true, eq_self, abs_eq_one_of_sq hs, div_one, hj, sign_mul_self hs]
  linarith

private theorem scalarRecovers_pure_right {ι : Type*} {s : ℝ} {D : ι → ℝ}
    (hs : s ^ 2 = 1) {j : ι} (hj : D j = s) {ε : ℝ} (hε : 0 ≤ ε) :
    ScalarRecovers ε 0 s D := by
  have h (i : {i : Fin 2 // trainedColumn 0 s i ≠ 0}) : i.val ≠ 0 := by
    intro hn
    exact i.property (by simp [trainedColumn, hn])
  have h' (i : {i : Fin 2 // trainedColumn 0 s i ≠ 0}) : i.val = 1 := Fin.eq_one_of_ne_zero _ (h i)
  refine ⟨fun _ => j, fun i i' _ => Subtype.ext ((h' i).trans (h' i').symm), fun i => ?_⟩
  simp only [trainedColumn, ite_eq_right (h i), abs_eq_one_of_sq hs, div_one, hj, sign_mul_self hs]
  linarith

private theorem interpreter_optimal_of_oracle {ι : Type*} [Fintype ι] {S τ w₁ w₂ s : ℝ} {D : ι → ℝ}
    (hτ : 0 ≤ τ) (hD : ∀ i, |D i| ≤ 1) (i : ι) (hs : s ^ 2 = 1) (hi : D i = s)
    (hsmall : ∀ x y, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → -τ ≤ s * (w₁ * x + w₂ * y)) :
    OptimalScalarInterpreter S τ w₁ w₂ D := by
  refine ⟨hD, fun E hE => ?_⟩
  unfold scalarInterpreterObjective
  have hI (D' : ι → ℝ) :
      Integrable (fun p : ℝ × ℝ => scalarDictionaryGain τ D' (w₁ * p.1 + w₂ * p.2)) (featureLaw S) :=
    integrable_law ((scalarDictionaryGain_continuous hτ D').comp (by fun_prop))
  apply integral_mono_ae (hI E) (hI D)
  filter_upwards [law_ae_unit S] with p hp
  have h := scalarDictionaryGain_eq_oracle hτ hD i hs hi (hsmall p.1 p.2 hp.1 hp.2)
  exact (scalarDictionaryGain_le_oracle hτ hE).trans_eq h.symm


/-- Every trained penalized optimum has an optimal width-three interpreter,
and every optimal width-three interpreter recovers its nonzero column. -/
theorem penalized_transfer {w₁ w₂ b₁ b₂ : ℝ}
    (h : GloballyMinimizes (1 / 100) 1 1 w₁ w₂ b₁ b₂) :
    (∃ D : Fin 3 → ℝ, OptimalScalarInterpreter (1 / 100) (19 / 20) w₁ w₂ D) ∧
    (∀ D : Fin 3 → ℝ, OptimalScalarInterpreter (1 / 100) (19 / 20) w₁ w₂ D →
      ScalarRecovers (1 / 4) w₁ w₂ D) := by
  rcases penalized_training_pure h with ⟨h₁, rfl, _, _⟩ | ⟨rfl, h₂, _, _⟩
  · constructor
    · refine ⟨fun _ => w₁, interpreter_optimal_of_oracle (by norm_num)
        (fun _ => (abs_eq_one_of_sq h₁).le) 0 h₁ rfl ?_⟩
      intro x y hx _
      simp only [zero_mul, add_zero, ← mul_assoc, sign_mul_self h₁, one_mul]
      linarith [hx.1]
    · intro D hD
      obtain ⟨j, hj⟩ := pure_dictionary_contains_trained_sign
        (by norm_num : 0 ≤ (1 / 100 : ℝ)) (by norm_num) (by norm_num : 0 < (19 / 20 : ℝ))
        (by norm_num) h₁ hD.1 (fun E hE => by
          have H := hD.2 E hE
          simpa only [interpreter_pure_left (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num)] using H)
      exact scalarRecovers_pure_left h₁ hj (by norm_num)
  · constructor
    · refine ⟨fun _ => w₂, interpreter_optimal_of_oracle (by norm_num)
        (fun _ => (abs_eq_one_of_sq h₂).le) 0 h₂ rfl ?_⟩
      intro x y _ hy
      simp only [zero_mul, zero_add, ← mul_assoc, sign_mul_self h₂, one_mul]
      linarith [hy.1]
    · intro D hD
      obtain ⟨j, hj⟩ := pure_dictionary_contains_trained_sign
        (by norm_num : 0 ≤ (1 / 100 : ℝ)) (by norm_num) (by norm_num : 0 < (19 / 20 : ℝ))
        (by norm_num) h₂ hD.1 (fun E hE => by
          have H := hD.2 E hE
          simpa only [interpreter_pure_right (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num)] using H)
      exact scalarRecovers_pure_right h₂ hj (by norm_num)

private theorem sign_witness (w : ℝ) : ∃ s : ℝ, s ^ 2 = 1 ∧ s * w = |w| := by
  rcases le_total 0 w with hw | hw
  · exact ⟨1, by norm_num, by simp [abs_of_nonneg hw]⟩
  · exact ⟨-1, by norm_num, by simp [abs_of_nonpos hw]⟩

private theorem weak_column_chooses_sign {τ w₁ w₂ : ℝ} (hτ : 0 ≤ τ) (hw : min |w₁| |w₂| ≤ τ) :
    ∃ s, s ^ 2 = 1 ∧ ∀ x y, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      -τ ≤ s * (w₁ * x + w₂ * y) := by
  have hn (s w : ℝ) (hs : s ^ 2 = 1) : -|w| ≤ s * w := by
    have he : |s * w| = |w| := by rw [abs_mul, abs_eq_one_of_sq hs, one_mul]
    simpa only [he] using neg_abs_le (s * w)
  rcases le_total |w₁| |w₂| with hw' | hw'
  · rw [min_eq_left hw'] at hw
    obtain ⟨s, hs, hsw⟩ := sign_witness w₂
    refine ⟨s, hs, fun x y hx hy => ?_⟩
    have H : 0 ≤ (s * w₂) * y := by rw [hsw]; exact mul_nonneg (abs_nonneg _) hy.1
    nlinarith only [mul_nonneg (show 0 ≤ s * w₁ + τ by linarith [hn s w₁ hs]) hx.1,
      H, mul_le_mul_of_nonneg_left hx.2 hτ]
  · rw [min_eq_right hw'] at hw
    obtain ⟨s, hs, hsw⟩ := sign_witness w₁
    refine ⟨s, hs, fun x y hx hy => ?_⟩
    have H : 0 ≤ (s * w₁) * x := by rw [hsw]; exact mul_nonneg (abs_nonneg _) hx.1
    nlinarith only [mul_nonneg (show 0 ≤ s * w₂ + τ by linarith [hn s w₂ hs]) hy.1,
      H, mul_le_mul_of_nonneg_left hy.2 hτ]

private theorem padded_scalar_not_recovers {w₁ w₂ s ε : ℝ} (h₁ : w₁ ≠ 0) (h₂ : w₂ ≠ 0)
    (hε : ε < 1) :
    ¬ ScalarRecovers ε w₁ w₂ (fun i : Fin 3 => if i = 0 then s else 0) := by
  rintro ⟨f, hfinj, he⟩
  let g (e : Fin 2) : {i : Fin 2 // trainedColumn w₁ w₂ i ≠ 0} :=
    ⟨e, by by_cases H : e = 0 <;> simp [trainedColumn, H, h₁, h₂]⟩
  apply O45.scalar_padded_dictionary_fails (0 : Fin 3) s
    (fun e => trainedColumn w₁ w₂ e / |trainedColumn w₁ w₂ e|) hε
  exact ⟨fun e => f (g e), fun _ _ h => congrArg Subtype.val (hfinj h), fun e => he (g e)⟩

/-- Every unpenalized training optimizer admits a width-three optimal
interpreter for which injective recovery fails. -/
theorem unpenalized_transfer {w₁ w₂ b₁ b₂ : ℝ}
    (h : GloballyMinimizes (1 / 100) 1 0 w₁ w₂ b₁ b₂) :
    ∃ D : Fin 3 → ℝ, OptimalScalarInterpreter (1 / 100) (19 / 20) w₁ w₂ D ∧
      ¬ ScalarRecovers (1 / 4) w₁ w₂ D := by
  obtain ⟨h₁, h₂⟩ := unpenalized_training_both_columns h
  obtain ⟨s, hs, hweak⟩ := weak_column_chooses_sign (by norm_num) (unpenalized_training_weak_column h).le
  let D : Fin 3 → ℝ := fun i => if i = 0 then s else 0
  have hD (i : Fin 3) : |D i| ≤ 1 := by
    by_cases H : i = 0 <;> simp [D, H, abs_eq_one_of_sq hs]
  exact ⟨D, interpreter_optimal_of_oracle (by norm_num) hD 0 hs (by simp [D]) hweak,
    padded_scalar_not_recovers h₁ h₂ (by norm_num)⟩


private theorem uniform_own_slope_lower {a : ℝ} (ha : 8 ≤ a) (b : ℝ) :
    2197 / 24000 ≤ ∫ x in 0..1, (relu (a * x + b) - x) ^ 2 := by
  let f := fun x => (relu (a * x + b) - x) ^ 2
  have hf : Continuous f := by dsimp [f, relu]; fun_prop
  have hnonneg (x : ℝ) : 0 ≤ f x := sq_nonneg _
  by_cases h : a * (13 / 20) + b ≤ 0
  · have hleft : (∫ x in 0..(13 / 20), f x) = 2197 / 24000 := by
      trans ∫ x in (0 : ℝ)..(13 / 20), x ^ 2
      · apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 13 / 20)] at hx
        have hx' := mul_le_mul_of_nonneg_left hx.2 (by linarith : 0 ≤ a)
        dsimp only [f]
        rw [relu, max_eq_left (by linarith only [h, hx'] : a * x + b ≤ 0), zero_sub, neg_sq]
      · norm_num [integral_pow]
    have hn : 0 ≤ ∫ x in (13 / 20)..1, f x :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ => hnonneg x
    change _ ≤ ∫ x in 0..1, f x
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (13 / 20)) (hf.intervalIntegrable (13 / 20) 1), hleft]
    linarith only [hn]
  · have hright : (1 / 10 : ℝ) ≤ ∫ x in (9 / 10)..1, f x := by
      have H := intervalIntegral.integral_mono_on (μ := volume)
        (a := (9 / 10 : ℝ)) (b := 1) (by norm_num)
        (continuous_const.intervalIntegrable _ _ (u := fun _ => (1 : ℝ)))
        (hf.intervalIntegrable _ _) (fun x hx => ?_)
      · norm_num at H
        exact H
      have ha' : 0 ≤ a := by linarith
      have hx' : 2 ≤ a * (x - 13 / 20) := by
        have H := mul_le_mul ha (show (1 / 4 : ℝ) ≤ x - 13 / 20 by linarith [hx.1])
          (by norm_num) ha'
        linarith only [H]
      have hpre : 2 ≤ a * x + b := by nlinarith only [lt_of_not_ge h, hx']
      have hpos : 1 ≤ a * x + b - x := by linarith only [hpre, hx.2]
      change 1 ≤ (relu (a * x + b) - x) ^ 2
      rw [relu, max_eq_right (by linarith : 0 ≤ a * x + b)]
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hpos 2
    have hn : 0 ≤ ∫ x in 0..(9 / 10), f x :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ => hnonneg x
    change _ ≤ ∫ x in 0..1, f x
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (9 / 10)) (hf.intervalIntegrable (9 / 10) 1)]
    linarith only [hn, hright]

/-- The witness law imposes a row cost strictly larger than the variance
as soon as its own squared column norm reaches eight. -/
theorem rowRisk_large_own_slope {a : ℝ} (ha : 8 ≤ a) (c b : ℝ) :
    variance (1 / 100) < rowRisk (1 / 100) a c b := by
  let S : ℝ := 1 / 100
  have hS : 0 ≤ S := by norm_num [S]
  have hS' : S ≤ 1 := by norm_num [S]
  let := coordinate_probability hS hS'
  let f := fun p : ℝ × ℝ => (relu (a * p.1 + c * p.2 + b) - p.1) ^ 2
  have hf : Integrable f (featureLaw S) := integrable_law (by dsimp [f, relu]; fun_prop)
  let A : ℝ := (1 - S) * (2197 / 24000)
  have hbound (y : ℝ) :
      A ≤ ∫ x, f (x, y) ∂coordinateLaw S := by
    rw [coordinate_integral hS hS' (by dsimp [f, relu]; fun_prop)]
    have H := uniform_own_slope_lower ha (c * y + b)
    have he : (fun x : ℝ => f (x, y)) = fun x => (relu (a * x + (c * y + b)) - x) ^ 2 := by
      funext x
      simp [f, add_assoc]
    rw [he]
    exact (mul_le_mul_of_nonneg_left H (sub_nonneg.mpr hS')).trans (le_add_of_nonneg_left
      (mul_nonneg hS (sq_nonneg _)))
  have hI : Integrable (fun y => ∫ x, f (x, y) ∂coordinateLaw S) (coordinateLaw S) :=
    hf.integral_prod_right
  have hrow : A ≤ rowRisk S a c b := by
    change A ≤ ∫ p, f p ∂featureLaw S
    change Integrable f ((coordinateLaw S).prod (coordinateLaw S)) at hf
    rw [featureLaw, integral_prod_symm f hf]
    have h := integral_mono (integrable_const A) hI hbound
    have hm : (coordinateLaw S).real univ = 1 := by simp [measureReal_def]
    rw [integral_const, hm, one_smul] at h
    exact h
  calc
    variance S < A := by norm_num [variance, A, S]
    _ ≤ _ := hrow

private theorem continuous_rowRisk (S : ℝ) :
    Continuous (fun t : ℝ × ℝ × ℝ => rowRisk S t.1 t.2.1 t.2.2) := by
  let K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let F : (ℝ × ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun t p =>
    (relu (t.1 * p.1 + t.2.1 * p.2 + t.2.2) - p.1) ^ 2
  let : IsFiniteMeasure (featureLaw S) := by unfold featureLaw; infer_instance
  have hF : Continuous F.uncurry := by dsimp [F, Function.uncurry, relu]; fun_prop
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hh := continuous_parametric_integral_of_continuous (μ := featureLaw S) hF hK
  rw [show (featureLaw S).restrict K = featureLaw S from
    Measure.restrict_eq_self_of_ae_mem (law_ae_unit S)] at hh
  exact hh

private theorem continuous_training_objective (S : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ => objective S 1 0 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hp₁ : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => (p.1 ^ 2, p.1 * p.2.1, p.2.2.1)) := by fun_prop
  have hp₂ : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => (p.2.1 ^ 2, p.1 * p.2.1, p.2.2.2)) := by fun_prop
  have h₁ := (continuous_rowRisk S).comp hp₁
  have h₂ := (continuous_rowRisk S).comp hp₂
  have H := h₁.add h₂
  change Continuous (fun p : ℝ × ℝ × ℝ × ℝ => rowRisk S (p.1^2) (p.1*p.2.1) p.2.2.1 + rowRisk S (p.2.1^2) (p.1*p.2.1) p.2.2.2) at H
  simpa [objective] using H


private def clipBias (b : ℝ) : ℝ := min 19 (max (-18) b)

private theorem clipBias_mem (b : ℝ) : clipBias b ∈ Icc (-18 : ℝ) 19 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

private theorem clipped_bias_pointwise {v x : ℝ} (b : ℝ) (hv : |v| ≤ 18) (hx : x ≤ 1) :
    (relu (v + clipBias b) - x) ^ 2 ≤ (relu (v + b) - x) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hv
  rcases lt_or_ge b (-18) with h | h
  · have hb : clipBias b = -18 := by
      rw [clipBias, max_eq_left h.le, min_eq_right (by norm_num)]
    simp only [hb, relu, max_eq_left (by linarith : v + (-18) ≤ 0),
      max_eq_left (by linarith : v + b ≤ 0)]
    exact le_rfl
  · rcases le_or_gt b 19 with h' | h'
    · have hb : clipBias b = b := by rw [clipBias, max_eq_right h, min_eq_right h']
      rw [hb]
    · have hb : clipBias b = 19 := by rw [clipBias, max_eq_right h, min_eq_left h'.le]
      simp only [hb, relu, max_eq_right (by linarith : 0 ≤ v + 19),
        max_eq_right (by linarith : 0 ≤ v + b)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2

private theorem rowRisk_clipped_bias_le {S a c : ℝ} (ha : |a| ≤ 9) (hc : |c| ≤ 9) (b : ℝ) :
    rowRisk S a c (clipBias b) ≤ rowRisk S a c b := by
  change (∫ p : ℝ × ℝ, (relu (a * p.1 + c * p.2 + clipBias b) - p.1) ^ 2 ∂featureLaw S) ≤
    ∫ p : ℝ × ℝ, (relu (a * p.1 + c * p.2 + b) - p.1) ^ 2 ∂featureLaw S
  apply integral_mono_ae (integrable_law (by unfold relu; fun_prop))
    (integrable_law (by unfold relu; fun_prop))
  filter_upwards [law_ae_unit S] with p hp
  have hv₁ : |a * p.1| ≤ 9 := by
    rw [abs_mul, abs_of_nonneg hp.1.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hp.1.2).trans ha
  have hv₂ : |c * p.2| ≤ 9 := by
    rw [abs_mul, abs_of_nonneg hp.2.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hp.2.2).trans hc
  have hv := (abs_add_le (a * p.1) (c * p.2)).trans (add_le_add hv₁ hv₂)
  exact clipped_bias_pointwise b (by linarith only [hv]) hp.1.2

/-- The unpenalized training objective attains its global minimum. A box
contains the variance sublevel after bias clipping, and each weight
outside the box already incurs more than the variance on its own row. -/
theorem unpenalized_training_attains :
    ∃ w₁ w₂ b₁ b₂ : ℝ, GloballyMinimizes (1 / 100) 1 0 w₁ w₂ b₁ b₂ := by
  let S : ℝ := 1 / 100
  let K : Set (ℝ × ℝ × ℝ × ℝ) :=
    Icc (-3) 3 ×ˢ (Icc (-3) 3 ×ˢ (Icc (-18) 19 ×ˢ Icc (-18) 19))
  let F (p : ℝ × ℝ × ℝ × ℝ) := objective S 1 0 p.1 p.2.1 p.2.2.1 p.2.2.2
  let p₀ : ℝ × ℝ × ℝ × ℝ := (1, 0, 0, 99 / 200)
  have hp₀ : p₀ ∈ K := by norm_num [p₀, K]
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨p, _, hp⟩ := hK.exists_isMinOn ⟨p₀, hp₀⟩ (continuous_training_objective S).continuousOn
  refine ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, fun v₁ v₂ d₁ d₂ => ?_⟩
  change F p ≤ objective S 1 0 v₁ v₂ d₁ d₂
  have hS : 0 ≤ S := by norm_num [S]
  have hS' : S ≤ 1 := by norm_num [S]
  have hvp : F p ≤ variance S := by
    have h := hp hp₀
    have h₀ := (O51Global.pure_objectives hS hS' 1 0).1
    have he : F p₀ = variance S := by
      change objective S 1 0 1 0 0 (99 / 200) = variance S
      have hm : (1 - S) / 2 = 99 / 200 := by norm_num [S]
      simpa only [hm, one_mul] using h₀
    exact h.trans_eq he
  by_cases h₁ : |v₁| ≤ 3
  · by_cases h₂ : |v₂| ≤ 3
    · let q : ℝ × ℝ × ℝ × ℝ := (v₁, v₂, clipBias d₁, clipBias d₂)
      have hq : q ∈ K := ⟨abs_le.mp h₁, abs_le.mp h₂, clipBias_mem d₁, clipBias_mem d₂⟩
      have hA (v : ℝ) (h : |v| ≤ 3) : |v ^ 2| ≤ 9 := by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by norm_num)
      have hC : |v₁ * v₂| ≤ 9 := by
        rw [abs_mul]
        exact (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hr₁ := rowRisk_clipped_bias_le (S := S) (hA v₁ h₁) hC d₁
      have hr₂ := rowRisk_clipped_bias_le (S := S) (hA v₂ h₂) hC d₂
      refine (hp hq).trans ?_
      simpa [F, q, objective] using add_le_add hr₁ hr₂
    · have hA : 8 ≤ v₂ ^ 2 := by
        have H := pow_lt_pow_left₀ (lt_of_not_ge h₂) (by norm_num : (0 : ℝ) ≤ 3) (by decide : 2 ≠ 0)
        rw [sq_abs] at H
        linarith
      have hR := rowRisk_large_own_slope hA (v₁ * v₂) d₂
      change variance S < _ at hR
      have hN := rowRisk_nonneg S (v₁ ^ 2) (v₁ * v₂) d₁
      exact hvp.trans (by simp [objective]; linarith)
  · have hA : 8 ≤ v₁ ^ 2 := by
      have H := pow_lt_pow_left₀ (lt_of_not_ge h₁) (by norm_num : (0 : ℝ) ≤ 3) (by decide : 2 ≠ 0)
      rw [sq_abs] at H
      linarith
    have hR := rowRisk_large_own_slope hA (v₁ * v₂) d₁
    change variance S < _ at hR
    have hN := rowRisk_nonneg S (v₂ ^ 2) (v₁ * v₂) d₂
    exact hvp.trans (by simp [objective]; linarith)

/-- The O45 transfer witness with nonempty training argmins and the two
opposite interpreter recovery quantifiers. The coding penalty is 2τ = 19/10. -/
theorem overcomplete_transfer_witness :
    (∃ w₁ w₂ b₁ b₂ : ℝ, GloballyMinimizes (1 / 100) 1 1 w₁ w₂ b₁ b₂) ∧
    (∃ w₁ w₂ b₁ b₂ : ℝ, GloballyMinimizes (1 / 100) 1 0 w₁ w₂ b₁ b₂) ∧
    (∀ w₁ w₂ b₁ b₂ : ℝ, GloballyMinimizes (1 / 100) 1 1 w₁ w₂ b₁ b₂ →
      (∃ D : Fin 3 → ℝ, OptimalScalarInterpreter (1 / 100) (19 / 20) w₁ w₂ D) ∧
      ∀ D : Fin 3 → ℝ, OptimalScalarInterpreter (1 / 100) (19 / 20) w₁ w₂ D →
        ScalarRecovers (1 / 4) w₁ w₂ D) ∧
    (∀ w₁ w₂ b₁ b₂ : ℝ, GloballyMinimizes (1 / 100) 1 0 w₁ w₂ b₁ b₂ →
      ∃ D : Fin 3 → ℝ, OptimalScalarInterpreter (1 / 100) (19 / 20) w₁ w₂ D ∧
        ¬ ScalarRecovers (1 / 4) w₁ w₂ D) :=
  ⟨⟨1, 0, 0, 99 / 200, penalized_training_attains⟩, unpenalized_training_attains,
    fun _ _ _ _ => penalized_transfer, fun _ _ _ _ => unpenalized_transfer⟩

end

end MAIS.O45Transfer

#print axioms MAIS.O45Transfer.rowRisk_ge_variance
#print axioms MAIS.O45Transfer.penalized_training_pure
#print axioms MAIS.O45Transfer.mixed_projection_beats_variance
#print axioms MAIS.O45Transfer.unpenalized_training_weak_column
#print axioms MAIS.O45Transfer.unpenalized_training_attains
#print axioms MAIS.O45Transfer.penalized_transfer
#print axioms MAIS.O45Transfer.unpenalized_transfer
#print axioms MAIS.O45Transfer.overcomplete_transfer_witness
-- Append in the original MAISO45Transfer module, with O45CosineBridge imported
-- at the top, so its proved private oracle witnesses remain accessible.
namespace MAIS.O45Transfer
open MAIS.PhaseSymmetry MeasureTheory Set
noncomputable section
theorem normalized_unpenalized_transfer {w₁ w₂ b₁ b₂ : ℝ}
    (h : GloballyMinimizes (1 / 100) 1 0 w₁ w₂ b₁ b₂) :
    ∃ D : Fin 3 → ℝ, OptimalScalarInterpreter (1 / 100) (19 / 20) w₁ w₂ D ∧
      ¬ Palomar.O45.ScalarCos (1 / 4) w₁ w₂ D := by
  obtain ⟨h₁, h₂⟩ := unpenalized_training_both_columns h
  obtain ⟨s, hs, hweak⟩ := weak_column_chooses_sign (by norm_num) (unpenalized_training_weak_column h).le
  let D : Fin 3 → ℝ := fun i => if i = 0 then s else 0
  have hD (i : Fin 3) : |D i| ≤ 1 := by
    by_cases H : i = 0 <;> simp [D, H, abs_eq_one_of_sq hs]
  exact ⟨D, interpreter_optimal_of_oracle (by norm_num) hD 0 hs (by simp [D]) hweak,
    Palomar.O45.padded_not_scalar_cos h₁ h₂⟩

theorem paper_transfer_witness :
    (∃ w₁ w₂ b₁ b₂ : ℝ, GloballyMinimizes (1 / 100) 1 1 w₁ w₂ b₁ b₂) ∧
    (∃ w₁ w₂ b₁ b₂ : ℝ, GloballyMinimizes (1 / 100) 1 0 w₁ w₂ b₁ b₂) ∧
    (∀ w₁ w₂ b₁ b₂ : ℝ, GloballyMinimizes (1 / 100) 1 1 w₁ w₂ b₁ b₂ →
      (∃ D : Fin 3 → ℝ, OptimalScalarInterpreter (1 / 100) (19 / 20) w₁ w₂ D) ∧
      ∀ D : Fin 3 → ℝ, OptimalScalarInterpreter (1 / 100) (19 / 20) w₁ w₂ D →
        Palomar.O45.ScalarCos (1 / 4) w₁ w₂ D) ∧
    (∀ w₁ w₂ b₁ b₂ : ℝ, GloballyMinimizes (1 / 100) 1 0 w₁ w₂ b₁ b₂ →
      ∃ D : Fin 3 → ℝ, OptimalScalarInterpreter (1 / 100) (19 / 20) w₁ w₂ D ∧
        ¬ Palomar.O45.ScalarCos (1 / 4) w₁ w₂ D) := by
  obtain ⟨a,b,c,_⟩ := overcomplete_transfer_witness
  refine ⟨a,b,?_,fun _ _ _ _ h=> normalized_unpenalized_transfer h⟩
  intro w v b₁ b₂ h
  obtain ⟨att,all⟩:=c w v b₁ b₂ h
  exact ⟨att,fun D hD=> Palomar.O45.raw_to_scalar_cos (by norm_num) D hD.1 (all D hD)⟩
#print axioms paper_transfer_witness
end
end MAIS.O45Transfer
