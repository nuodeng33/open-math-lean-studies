import MAISO51Moments
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul

/-!
# Opposite-sign row comparison for O51
-/

open MeasureTheory Set
open scoped Interval
open MAIS.PhaseSymmetry

namespace MAIS.O51Sign

noncomputable section

/-- Atom plus the integral to the right of the bias for a positive cross coefficient. -/
def nuisancePlus (F : ℝ → ℝ) (S c b : ℝ) : ℝ :=
  S * F b + ((1 - S) / c) * ∫ z in b..(b + c), F z

/-- Atom plus the integral to the left of the bias for a negative cross coefficient. -/
def nuisanceMinus (F : ℝ → ℝ) (S c b : ℝ) : ℝ :=
  S * F b + ((1 - S) / c) * ∫ z in (b - c)..b, F z

private theorem primitive_derivative {F : ℝ → ℝ} (hF : Continuous F) (b : ℝ) :
    HasDerivAt (fun u => ∫ z in (0 : ℝ)..u, F z) (F b) b :=
  intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
    hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt

theorem nuisancePlus_derivative {F : ℝ → ℝ} {S c b G : ℝ}
    (hF : Continuous F) (hG : HasDerivAt F G b) :
    HasDerivAt (nuisancePlus F S c) (S * G + (1 - S) / c * (F (b + c) - F b)) b := by
  let A := fun u => ∫ z in (0 : ℝ)..u, F z
  have hplus : HasDerivAt (fun u => A (u + c)) (F (b + c)) b := by
    simpa only [one_mul, mul_one] using
      (primitive_derivative hF (b + c)).comp b ((hasDerivAt_id b).add_const c)
  have hd := (hG.const_mul S).add ((hplus.sub (primitive_derivative hF b)).const_mul ((1-S)/c))
  convert hd using 1
  funext u
  change S * F u + (1 - S) / c * (∫ z in u..(u+c), F z) =
    S * F u + (1 - S) / c * (A (u+c) - A u)
  rw [show A (u + c) - A u = (∫ z in u..(u + c), F z) from
    intervalIntegral.integral_interval_sub_left (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]

theorem nuisanceMinus_derivative {F : ℝ → ℝ} {S c b G : ℝ}
    (hF : Continuous F) (hG : HasDerivAt F G b) :
    HasDerivAt (nuisanceMinus F S c) (S * G + (1 - S) / c * (F b - F (b - c))) b := by
  let A := fun u => ∫ z in (0 : ℝ)..u, F z
  have hminus : HasDerivAt (fun u => A (u - c)) (F (b - c)) b := by
    simpa only [one_mul, mul_one] using
      (primitive_derivative hF (b - c)).comp b ((hasDerivAt_id b).sub_const c)
  have hd := (hG.const_mul S).add
    (((primitive_derivative hF b).sub hminus).const_mul ((1-S)/c))
  convert hd using 1
  funext u
  change S * F u + (1 - S) / c * (∫ z in (u-c)..u, F z) =
    S * F u + (1 - S) / c * (A u - A (u-c))
  rw [show A u - A (u - c) = (∫ z in (u - c)..u, F z) from
    intervalIntegral.integral_interval_sub_left (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]

/-- Reversing the integration interval keeps the continuous term and moves the atom. -/
theorem nuisance_reverse_difference (F : ℝ → ℝ) (S c b : ℝ) :
    nuisancePlus F S c b - nuisanceMinus F S c (b + c) = S * (F b - F (b + c)) := by
  unfold nuisancePlus nuisanceMinus
  rw [add_sub_cancel_right]
  ring

/-- Recentring at an equal-risk level compares the two overhanging integrals. -/
theorem nuisance_recenter {F : ℝ → ℝ} {S c b r : ℝ} (hF : Continuous F)
    (hq : 0 < (1 - S) / c) (hr : r < b + c)
    (heq : F r = F b)
    (hle : ∀ x ∈ Icc 0 (b + c - r), F (b - x) ≤ F (r + x)) :
    nuisanceMinus F S c r ≤ nuisancePlus F S c b ∧
    ((∃ x ∈ Icc 0 (b + c - r), F (b - x) < F (r + x)) →
      nuisanceMinus F S c r < nuisancePlus F S c b) := by
  let l := b + c - r
  have hl : 0 < l := sub_pos.mpr hr
  have h₁ : (∫ x in 0..l, F (b - x)) = ∫ x in (r - c)..b, F x := by
    rw [intervalIntegral.integral_comp_sub_left]
    congr 1 <;> dsimp [l] <;> ring
  have h₂ : (∫ x in 0..l, F (r + x)) = ∫ x in r..(b + c), F x := by
    rw [intervalIntegral.integral_comp_add_left]
    congr 1 <;> dsimp [l] <;> ring
  have h₃ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hF.intervalIntegrable (r - c) b) (hF.intervalIntegrable b r)
  have h₄ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hF.intervalIntegrable b r) (hF.intervalIntegrable r (b + c))
  have hfc : Continuous (fun x => F (b - x)) := hF.comp (by fun_prop)
  have hgc : Continuous (fun x => F (r + x)) := hF.comp (by fun_prop)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hl.le
    (hfc.intervalIntegrable 0 l) (hgc.intervalIntegrable 0 l) hle
  have hdiff : nuisancePlus F S c b - nuisanceMinus F S c r =
      (1 - S) / c * ((∫ x in 0..l, F (r + x)) - (∫ x in 0..l, F (b - x))) := by
    unfold nuisancePlus nuisanceMinus
    rw [heq, h₁, h₂, ← h₃, ← h₄]
    ring
  constructor
  · exact sub_nonneg.mp (hdiff.symm ▸ mul_nonneg hq.le (sub_nonneg.mpr hmono))
  · intro hlt
    have hstrict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hl
      hfc.continuousOn hgc.continuousOn (fun x hx => hle x ⟨hx.1.le, hx.2⟩) hlt
    exact sub_pos.mp (hdiff.symm ▸ mul_pos hq (sub_pos.mpr hstrict))


/-- The three comparisons at a minimizing positive-cross bias. The shape assumptions refer
to the one-variable target risk, before averaging over its nuisance coordinate. -/
theorem nuisance_comparison_of_shape {F G : ℝ → ℝ} {S c b p m : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hc : 0 < c) (hpm : p < m) (hF : Continuous F)
    (hD : ∀ z, HasDerivAt F (G z) z)
    (hflat : ∀ z ≤ p, F z = F p)
    (hneg : ∀ z, G z < 0 → p < z ∧ z < m)
    (hzero : ∀ z, G z = 0 → z ≤ p ∨ z = m)
    (hpos : ∀ z, m < z → 0 < G z)
    (hdown : StrictAntiOn F (Icc p m)) (hup : StrictMonoOn F (Ici m))
    (hover : ∀ l r, p < l → l < m → m < r → F r = F l →
      ∀ x ≥ 0, F (l - x) ≤ F (r + x) ∧ (l < 0 → 0 < x → F (l - x) < F (r + x)))
    (hlive : p < b + c) (hmin : ∀ d, nuisancePlus F S c b ≤ nuisancePlus F S c d) :
    ∃ d, nuisanceMinus F S c d ≤ nuisancePlus F S c b ∧
      (b < 0 → nuisanceMinus F S c d < nuisancePlus F S c b) := by
  have hq : 0 < (1 - S) / c := div_pos (sub_pos.mpr hS') hc
  have hlocal : IsLocalMin (nuisancePlus F S c) b :=
    Filter.Eventually.of_forall hmin
  have hstat := hlocal.hasDerivAt_eq_zero (nuisancePlus_derivative hF (hD b))
  have hrev := nuisance_reverse_difference F S c b
  rcases lt_trichotomy (F (b + c)) (F b) with hlt | heq | hgt
  · have hd := mul_pos hS (sub_pos.mpr hlt)
    exact ⟨b+c, by linarith, fun _ => by linarith⟩
  · have hz : G b = 0 := by rw [heq, sub_self, mul_zero, add_zero, mul_eq_zero] at hstat
                            exact hstat.resolve_left hS.ne'
    have hb : b ≤ p := by
      rcases hzero b hz with hp | hb
      · exact hp
      · exfalso
        have hh := hup (show b ∈ Ici m from hb.ge)
          (show b+c ∈ Ici m from by change m ≤ b+c; linarith) (lt_add_of_pos_right _ hc)
        linarith
    have hbc : m < b + c := by
      by_contra! hle
      have hh := hdown (show p ∈ Icc p m from ⟨le_rfl,hpm.le⟩)
        (show b+c ∈ Icc p m from ⟨hlive.le,hle⟩) hlive
      rw [heq, hflat b hb] at hh
      exact (lt_irrefl _ hh)
    have hDrev := nuisanceMinus_derivative (S := S) (c := c) hF (hD (b+c))
    rw [add_sub_cancel_right, heq, sub_self, mul_zero, add_zero] at hDrev
    have hnot : ¬ (∀ d, nuisanceMinus F S c (b+c) ≤ nuisanceMinus F S c d) := by
      intro h
      have hlocal : IsLocalMin (nuisanceMinus F S c) (b+c) :=
        Filter.Eventually.of_forall h
      exact (mul_pos hS (hpos _ hbc)).ne' (hlocal.hasDerivAt_eq_zero hDrev)
    push_neg at hnot
    obtain ⟨d, hd⟩ := hnot
    rw [heq, sub_self, mul_zero] at hrev
    exact ⟨d, by linarith, fun _ => by linarith⟩
  · have hgb : G b < 0 := by
      have hp := mul_pos hq (sub_pos.mpr hgt)
      by_contra! hn
      linarith [mul_nonneg hS.le hn]
    obtain ⟨hpb, hbm⟩ := hneg b hgb
    have hbc : m < b+c := by
      by_contra! hle
      have hh := hdown (show b ∈ Icc p m from ⟨hpb.le,hbm.le⟩)
        (show b+c ∈ Icc p m from ⟨(hpb.trans (lt_add_of_pos_right _ hc)).le,hle⟩)
        (lt_add_of_pos_right _ hc)
      linarith
    have hfm := hdown (show b ∈ Icc p m from ⟨hpb.le,hbm.le⟩)
      (show m ∈ Icc p m from ⟨hpm.le,le_rfl⟩) hbm
    obtain ⟨r, hr, hre⟩ := intermediate_value_Icc hbc.le hF.continuousOn
      (show F b ∈ Icc (F m) (F (b+c)) from ⟨hfm.le,hgt.le⟩)
    have hmr : m < r := by
      rcases hr.1.eq_or_lt with h | h
      · rw [← h] at hre
        linarith
      · exact h
    have hrbc : r < b+c := by
      rcases hr.2.eq_or_lt with h | h
      · rw [h] at hre
        linarith
      · exact h
    have hn := nuisance_recenter hF hq hrbc hre
      (fun x hx => (hover b r hpb hbm hmr hre x hx.1).1)
    refine ⟨r, hn.1, fun hb => hn.2 ?_⟩
    have hl : 0 < b + c - r := sub_pos.mpr hrbc
    exact ⟨b+c-r, ⟨hl.le,le_rfl⟩, (hover b r hpb hbm hmr hre _ hl.le).2 hb hl⟩


open MAIS.AlignmentFrontier (coordinateLaw)

theorem coordinate_support (S : ℝ) :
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

theorem coordinate_probability {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    IsProbabilityMeasure (coordinateLaw S) := by
  constructor
  simp only [coordinateLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_add hS (sub_nonneg.mpr hS')]
  norm_num

theorem continuous_coordinate {S : ℝ}
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (coordinateLaw S) := by
  have hi := hf.continuousOn.integrableOn_compact (μ := coordinateLaw S)
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (coordinate_support S)] at hi

private theorem continuous_feature {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Integrable f (featureLaw S) := by
  letI := featureLaw_probability hS hS'
  have hi := hf.continuousOn.integrableOn_compact (μ := featureLaw S)
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (law_support S)] at hi

theorem integral_coordinate {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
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

/-- Squared target risk at a fixed nuisance offset. -/
def targetRisk (S a z : ℝ) : ℝ :=
  ∫ x, (relu (a*x+z)-x)^2 ∂coordinateLaw S

theorem rowRisk_condition {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    (a c b : ℝ) :
    rowRisk S a c b = ∫ y, targetRisk S a (c*y+b) ∂coordinateLaw S := by
  letI := coordinate_probability hS hS'
  let f : ℝ × ℝ → ℝ := fun p => (relu (a * p.1 + c * p.2 + b) - p.1) ^ 2
  have hi := continuous_feature hS hS' (f := f) (by unfold f relu; fun_prop)
  change ∫ p, f p ∂featureLaw S = _
  rw [featureLaw] at hi ⊢
  rw [integral_prod_symm f hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    unfold targetRisk
    dsimp [f]
    simp only [add_assoc]

/-- Fubini and an affine substitution give the two interval losses for the physical row. -/
theorem rowRisk_interval_forms {S c : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (hc : 0 < c)
    (a b : ℝ) (hF : Continuous (targetRisk S a)) :
    rowRisk S a c b = nuisancePlus (targetRisk S a) S c b ∧
    rowRisk S a (-c) b = nuisanceMinus (targetRisk S a) S c b := by
  have hcont (d : ℝ) : Continuous (fun y => targetRisk S a (d*y+b)) :=
    hF.comp (show Continuous (fun y : ℝ => d*y+b) by fun_prop)
  have affine (d : ℝ) (hd : d ≠ 0) :
      (∫ y in (0 : ℝ)..1, targetRisk S a (d*y+b)) =
        (∫ z in b..(b+d), targetRisk S a z) / d := by
    simpa [add_comm b d, div_eq_inv_mul] using
      (intervalIntegral.integral_comp_mul_add (f := targetRisk S a)
        (a := 0) (b := 1) hd b)
  constructor
  · rw [rowRisk_condition hS hS', integral_coordinate hS hS' (hcont c),
      affine c hc.ne', nuisancePlus]
    simp only [mul_zero, zero_add]
    ring
  · rw [rowRisk_condition hS hS', integral_coordinate hS hS' (hcont (-c)),
      affine (-c) (neg_ne_zero.mpr hc.ne'), nuisanceMinus]
    rw [show b + -c = b-c by ring, intervalIntegral.integral_symm b (b-c)]
    simp only [mul_zero, zero_add]
    ring

private abbrev featureMean := MAIS.O51LocalBoundary.mean

theorem coordinate_affine_square {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    (u b : ℝ) :
    (∫ x, (u*x+b)^2 ∂coordinateLaw S) =
      variance S * u^2 + (b + u * MAIS.O51LocalBoundary.mean S)^2 := by
  rw [integral_coordinate hS hS' (by fun_prop)]
  have he : (fun x : ℝ => (u*x+b)^2) = fun x => (u^2*x^2 + 2*u*b*x) + b^2 := by
    funext x
    ring
  have hc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 1 :=
    fun f hf => hf.intervalIntegrable 0 1
  rw [he, intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const]
  unfold variance MAIS.O51LocalBoundary.mean
  simp only [smul_eq_mul]
  ring

private theorem affine_joint_square {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    (u c b : ℝ) :
    (∫ p : ℝ × ℝ, (u*p.1+c*p.2+b)^2 ∂featureLaw S) =
      variance S * (u^2 + c^2) + (b + (u+c) * featureMean S)^2 := by
  letI := coordinate_probability hS hS'
  let f : ℝ × ℝ → ℝ := fun p => (u*p.1+c*p.2+b)^2
  have hi := continuous_feature hS hS' (f := f) (by unfold f; fun_prop)
  change ∫ p, f p ∂featureLaw S = _
  rw [featureLaw] at hi ⊢
  rw [integral_prod_symm f hi]
  have hh (y : ℝ) : (∫ x, f (x,y) ∂coordinateLaw S) =
      variance S * u^2 + (c*y+(b + u * featureMean S))^2 := by
    convert coordinate_affine_square hS hS' u (c*y+b) using 1
    · congr 1
      funext x
      simp only [f]
      ring
    · ring
  simp_rw [hh]
  rw [integral_add (integrable_const _) (continuous_coordinate (by fun_prop)),
    integral_const, coordinate_affine_square hS hS']
  have hmass : (coordinateLaw S).real univ = 1 := by simp [measureReal_def]
  simp only [hmass, one_smul]
  ring

/-- A row whose preactivation stays nonnegative on the feature square has
exactly its affine risk. -/
theorem rowRisk_of_nonnegative_preactivation {S a c b : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    (ha : 0 ≤ a) (hb : -min 0 c ≤ b) :
    rowRisk S a c b =
      variance S * ((a-1)^2 + c^2) + (b + (a-1+c) * MAIS.O51LocalBoundary.mean S)^2 := by
  rw [← affine_joint_square hS hS' (a-1) c b]
  change (∫ p : ℝ × ℝ, (relu (a*p.1+c*p.2+b)-p.1)^2 ∂featureLaw S) = _
  apply integral_congr_ae
  filter_upwards [law_support S] with p hp
  have hcy : min 0 c ≤ c * p.2 := by
    by_cases hc : 0 ≤ c
    · rw [min_eq_left hc]
      exact mul_nonneg hc hp.2.1
    · rw [min_eq_right (le_of_not_ge hc)]
      simpa only [mul_one] using mul_le_mul_of_nonpos_left hp.2.2 (le_of_not_ge hc)
  have hh : 0 ≤ a*p.1+c*p.2+b := by
    linarith only [mul_nonneg ha hp.1.1, hcy, hb]
  rw [relu, max_eq_right hh]
  ring

/-- A row with nonnegative coefficients and bias has exactly its affine risk. -/
theorem rowRisk_nonnegative_affine {S a c b : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    rowRisk S a c b =
      variance S * ((a-1)^2 + c^2) + (b + (a-1+c) * featureMean S)^2 := by
  exact rowRisk_of_nonnegative_preactivation hS hS' ha (by simpa [min_eq_left hc] using hb)


open MAIS.O51Moments

/-- The fixed-offset risk is a combination of the one-dimensional clipped moments. -/
theorem targetRisk_moments {S a : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (ha : a ≠ 0)
    (z : ℝ) :
    targetRisk S a z = S * relu z ^ 2 +
      (1-S) * (1/3 + intervalMoment 2 a z - 2 * weightedIntervalMoment 1 a z) := by
  unfold targetRisk
  rw [integral_coordinate hS hS' (by unfold relu; fun_prop)]
  have he : (fun x : ℝ => (relu (a*x+z)-x)^2) = fun x =>
      (x^2 + relu (a*x+z)^2) - 2 * (x*relu (a*x+z)) := by
    funext x
    ring
  have hc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 1 :=
    fun f hf => hf.intervalIntegrable 0 1
  rw [he, intervalIntegral.integral_sub (hc _ (by unfold relu; fun_prop))
    (hc _ (by unfold relu; fun_prop)),
    intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by unfold relu; fun_prop)),
    intervalIntegral.integral_const_mul, integral_pow, integral_relu_affine 2 (by decide) ha]
  have hW := integral_weighted_relu_affine 1 (by decide) ha z
  simp only [pow_one] at hW
  rw [hW]
  norm_num

/-- Derivative of the target risk, with the ReLU clipping breakpoints made explicit. -/
def targetDerivative (S a z : ℝ) : ℝ :=
  if z ≤ -a then 0 else if z ≤ 0
    then (1-S) * (a-1 + 2*z + (a+1)*z^2/a^2)
    else 2*z + (1-S)*(a-1)

theorem hasDerivAt_targetRisk {S a : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (ha : 0 < a)
    (z : ℝ) : HasDerivAt (targetRisk S a) (targetDerivative S a z) z := by
  rw [show targetRisk S a = fun u => S * relu u ^ 2 +
      (1-S) * (1/3 + intervalMoment 2 a u - 2 * weightedIntervalMoment 1 a u) from
      funext (targetRisk_moments hS hS' ha.ne')]
  have h₂ : HasDerivAt (fun u => relu u ^ 2) (2 * relu z) z := by
    convert hasDerivAt_relu_pow_succ 1 (by decide) z using 1; norm_num
  have h₃ : HasDerivAt (fun u => relu u ^ 3) (3 * relu z ^ 2) z := by
    convert hasDerivAt_relu_pow_succ 2 (by decide) z using 1; norm_num
  have h₂a : HasDerivAt (fun u => relu (a+u) ^ 2) (2 * relu (a+z)) z := by
    convert (hasDerivAt_relu_pow_succ 1 (by decide) (a+z)).comp z ((hasDerivAt_id z).const_add a) using 1; norm_num
  have h₃a : HasDerivAt (fun u => relu (a+u) ^ 3) (3 * relu (a+z) ^ 2) z := by
    convert (hasDerivAt_relu_pow_succ 2 (by decide) (a+z)).comp z ((hasDerivAt_id z).const_add a) using 1; norm_num
  have hI₁ : HasDerivAt (intervalMoment 1 a) ((2 * relu (a+z) - 2*relu z)/(a*2)) z := by
    convert (h₂a.sub h₂).div_const (a*2) using 1
    funext u
    norm_num [intervalMoment]
  have hI₂ : HasDerivAt (intervalMoment 2 a) ((3 * relu (a+z)^2 - 3*relu z^2)/(a*3)) z := by
    convert (h₃a.sub h₃).div_const (a*3) using 1
    funext u
    norm_num [intervalMoment]
  have hW := (hI₂.sub ((hasDerivAt_id z).mul hI₁)).div_const a
  have hd := (h₂.const_mul S).add
    (((hI₂.const_add (1/3)).sub (hW.const_mul 2)).const_mul (1-S))
  convert hd using 1
  unfold targetDerivative
  simp only [intervalMoment, id_eq, one_mul]
  by_cases hdead : z ≤ -a
  · simp only [if_pos hdead, relu, max_eq_left (by linarith : a+z ≤ 0),
      max_eq_left (by linarith : z ≤ 0)]
    ring
  · simp only [if_neg hdead, relu, max_eq_right (by linarith : 0 ≤ a+z)]
    by_cases hz : z ≤ 0
    · rw [if_pos hz, max_eq_left hz]
      norm_num
      field_simp [ha.ne']; ring_nf; simp
    · rw [if_neg hz, max_eq_right (le_of_not_ge hz)]
      norm_num
      field_simp [ha.ne']; ring

theorem targetRisk_continuous {S a : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (ha : 0 < a) :
    Continuous (targetRisk S a) :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_targetRisk hS hS' ha z).continuousAt


/-- For equal risk at two offsets, convexity of the derivative gives the sign of
the sum of the endpoint derivatives. Strict convexity on the negative segment
makes this inequality strict at a negative left endpoint. -/
theorem derivative_sum_at_equal_risk {F G : ℝ → ℝ} {p l r : ℝ}
    (hD : ∀ z, HasDerivAt F (G z) z) (hC : ContinuousOn G (Ici p))
    (hconv : ConvexOn ℝ (Ici p) G) (hstrict : StrictConvexOn ℝ (Icc p 0) G)
    (hpl : p ≤ l) (hlr : l < r) (heq : F r = F l) :
    0 ≤ G l + G r ∧ (l < 0 → 0 < G l + G r) := by
  have hden : r-l ≠ 0 := sub_ne_zero.mpr hlr.ne'
  let A := fun z => ((r-z)*G l + (z-l)*G r)/(r-l)
  have hAC : Continuous A := by dsimp [A]; fun_prop
  have hGlr : ContinuousOn G (Icc l r) := hC.mono fun x hx => hpl.trans hx.1
  have hGint : IntervalIntegrable G volume l r := hGlr.intervalIntegrable_of_Icc hlr.le
  have hI : (∫ z in l..r, G z) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hD z) hGint, heq,
      sub_self]
  have hchord (z : ℝ) (hz : z ∈ Icc l r) : G z ≤ A z := by
    have hA : 0 ≤ (r-z)/(r-l) := div_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hlr.le)
    have hB : 0 ≤ (z-l)/(r-l) := div_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hlr.le)
    have hsum : (r-z)/(r-l)+(z-l)/(r-l)=1 := by field_simp [hden]; ring
    have h := hconv.2 (show l ∈ Ici p from hpl)
      (show r ∈ Ici p from hpl.trans hlr.le) hA hB hsum
    simp only [smul_eq_mul] at h
    have he : (r-z)/(r-l)*l + (z-l)/(r-l)*r = z := by field_simp [hden]; ring
    rw [he] at h
    dsimp [A]
    convert h using 1; ring
  have hAI : (∫ z in l..r, A z) = (r-l)*(G l + G r)/2 := by
    have hh : A = fun z => ((G r-G l)/(r-l))*z + (r*G l-l*G r)/(r-l) := by
      funext z
      dsimp [A]
      ring
    rw [hh, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
      integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp [hden]
    ring
  have hle := intervalIntegral.integral_mono_on (μ := volume) hlr.le hGint
    (hAC.intervalIntegrable _ _) hchord
  rw [hI, hAI] at hle
  constructor
  · exact nonneg_of_mul_nonneg_right (show 0 ≤ (r-l) * (G l + G r) by linarith [hle])
      (sub_pos.mpr hlr)
  · intro hl0
    let e := min r 0
    have hle' : l < e := lt_min hlr hl0
    have her : e ≤ r := min_le_left _ _
    have he0 : e ≤ 0 := min_le_right _ _
    have hmid := hstrict.2 (show l ∈ Icc p 0 from ⟨hpl,hl0.le⟩)
      (show e ∈ Icc p 0 from ⟨hpl.trans hle'.le,he0⟩)
      hle'.ne (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num)
      (show (1:ℝ)/2 + 1/2 = 1 by norm_num)
    simp only [smul_eq_mul] at hmid
    have hAe := hchord e ⟨hle'.le,her⟩
    have hAmid : A ((1/2:ℝ)*l + (1/2:ℝ)*e) = (G l + A e)/2 := by
      dsimp [A]
      field_simp [hden]; ring
    have hint := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlr
      hGlr hAC.continuousOn (fun x hx => hchord x ⟨hx.1.le,hx.2⟩)
      ⟨(1/2:ℝ)*l + (1/2:ℝ)*e, ⟨by linarith,by linarith⟩, by rw [hAmid]; linarith⟩
    rw [hI,hAI] at hint
    exact pos_of_mul_pos_right (show 0 < (r-l) * (G l + G r) by linarith [hint])
      (sub_nonneg.mpr hlr.le)

/-- Equal-risk recentering bounds the left overhang by the right one.
The derivative is zero on the inactive tail and positive to the right of the
minimum, while on the active range its convexity orders equal-length increments. -/
theorem overhang_of_convex_derivative {F G : ℝ → ℝ} {p m l r : ℝ}
    (hD : ∀ z, HasDerivAt F (G z) z) (hC : ContinuousOn G (Ici p))
    (hconv : ConvexOn ℝ (Ici p) G) (hstrict : StrictConvexOn ℝ (Icc p 0) G)
    (hflat : ∀ z ≤ p, G z = 0) (hpos : ∀ z > m, 0 < G z)
    (hpl : p < l) (hlm : l < m) (hmr : m < r) (heq : F r = F l) :
    ∀ x ≥ 0, F (l-x) ≤ F (r+x) ∧ (l < 0 → 0 < x → F (l-x) < F (r+x)) := by
  have hlr := hlm.trans hmr
  have hs := derivative_sum_at_equal_risk hD hC hconv hstrict hpl.le hlr heq
  let H : ℝ → ℝ := fun x => F (r+x) - F (l-x)
  have hH (x : ℝ) : HasDerivAt H (G (r+x) + G (l-x)) x := by
    have hR := (hD (r+x)).comp x ((hasDerivAt_id x).const_add r)
    have hL := (hD (l-x)).comp x ((hasDerivAt_id x).const_sub l)
    simpa [H, Function.comp_def] using hR.sub hL
  have hHcont : Continuous H := continuous_iff_continuousAt.mpr fun x => (hH x).continuousAt
  have hHs (x : ℝ) (hx : 0 < x) :
      0 ≤ G (r+x) + G (l-x) ∧ (l < 0 → 0 < G (r+x) + G (l-x)) := by
    by_cases hpx : p ≤ l-x
    · have hRx : p ≤ r+x := by linarith
      have h₁ := hconv.slope_mono_adjacent (show l-x ∈ Ici p from hpx)
        (show r ∈ Ici p from hpl.le.trans hlr.le) (by linarith : l-x < l) hlr
      have h₂ := hconv.slope_mono_adjacent (show l ∈ Ici p from hpl.le)
        (show r+x ∈ Ici p from hRx) hlr (lt_add_of_pos_right _ hx)
      have hh := h₁.trans h₂
      rw [show l-(l-x)=x by ring, show r+x-r=x by ring] at hh
      have hdiff := (div_le_div_iff_of_pos_right hx).mp hh
      exact ⟨by linarith [hs.1], fun hn => by linarith [hs.2 hn]⟩
    · rw [hflat _ (le_of_not_ge hpx), add_zero]
      have hp := hpos (r+x) (by linarith)
      exact ⟨hp.le, fun _ => hp⟩
  have hder (x : ℝ) (hx : x ∈ interior (Ici (0:ℝ))) : 0 ≤ deriv H x := by
    rw [(hH x).deriv]
    rw [interior_Ici] at hx
    exact (hHs x hx).1
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hHcont.continuousOn
    (fun x _ => (hH x).differentiableAt.differentiableWithinAt) hder
  have hz : H 0 = 0 := by simp [H, heq]
  intro x hx
  have hle := hmono (show 0 ∈ Ici (0:ℝ) from mem_Ici.mpr le_rfl) (show x ∈ Ici (0:ℝ) from hx) hx
  rw [hz] at hle
  refine ⟨sub_nonneg.mp hle, fun hn hp => ?_⟩
  have hstrictmono := strictMonoOn_of_deriv_pos (convex_Ici (0:ℝ)) hHcont.continuousOn
    (fun y hy => by
      rw [interior_Ici] at hy
      rw [(hH y).deriv]
      exact (hHs y hy).2 hn)
  have hh := hstrictmono (show 0 ∈ Ici (0:ℝ) from mem_Ici.mpr le_rfl)
    (show x ∈ Ici (0:ℝ) from hx) hp
  rw [hz] at hh
  exact sub_pos.mp hh


/-- The unique minimizing offset before adding the nuisance coordinate. -/
def targetMinimum (S a : ℝ) : ℝ :=
  if a ≤ 1 then (1-a)*(1-S)/2 else -a*(a-1)/(a+1)

private theorem targetMinimum_after_clipping {S a : ℝ} (hS : S ≤ 1) (ha : 0 < a) :
    -a < targetMinimum S a := by
  unfold targetMinimum
  split
  · rename_i h
    have hp := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hS)
    linarith
  · apply (lt_div_iff₀ (by positivity : 0 < a+1)).mpr
    nlinarith

private theorem targetSlope_signs {S a z : ℝ} (hS : S < 1) (ha : 0 < a) (hz : -a < z) :
    (z < targetMinimum S a → targetDerivative S a z < 0) ∧
    (z = targetMinimum S a → targetDerivative S a z = 0) ∧
    (targetMinimum S a < z → 0 < targetDerivative S a z) := by
  let m₀ : ℝ := -a*(a-1)/(a+1)
  let m₁ : ℝ := (1-a)*(1-S)/2
  have hfactor (h : z ≤ 0) :
      targetDerivative S a z = (((1-S)*(1+z/a)*(a+1))/a)*(z-m₀) := by
    simp only [targetDerivative, if_neg (not_le.mpr hz), if_pos h, m₀]
    field_simp [ha.ne', show a+1 ≠ 0 by positivity]
    ring
  have hfacpos : 0 < ((1-S)*(1+z/a)*(a+1))/a := by
    have hzz : -1 < z/a := (lt_div_iff₀ ha).mpr (by simpa using hz)
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr hS) (by linarith)) (by positivity)) ha
  have hline (h : 0 < z) : targetDerivative S a z = 2*(z-m₁) := by
    simp only [targetDerivative, if_neg (not_le.mpr hz), if_neg (not_le.mpr h), m₁]
    ring
  rcases lt_trichotomy a 1 with hlt | heq | hgt
  · have hm₀ : 0 < m₀ := div_pos (by nlinarith [mul_pos ha (sub_pos.mpr hlt)]) (by positivity)
    have hm₁ : 0 < m₁ := div_pos (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hS)) (by norm_num)
    rw [targetMinimum, if_pos hlt.le]
    change (z < m₁ → _) ∧ (z = m₁ → _) ∧ (m₁ < z → _)
    by_cases hzn : z ≤ 0
    · rw [hfactor hzn]
      exact ⟨fun _ => mul_neg_of_pos_of_neg hfacpos (by linarith),
        fun h => by linarith, fun h => by linarith⟩
    · rw [hline (lt_of_not_ge hzn)]
      exact ⟨fun h => by linarith, fun h => by rw [h,sub_self,mul_zero],
        fun h => by linarith⟩
  · have hm₀ : m₀ = 0 := by simp [m₀, heq]
    have hm₁ : m₁ = 0 := by simp [m₁, heq]
    rw [targetMinimum, if_pos heq.le]
    change (z < m₁ → _) ∧ (z = m₁ → _) ∧ (m₁ < z → _)
    rw [hm₁]
    by_cases hzn : z ≤ 0
    · rw [hfactor hzn, hm₀, sub_zero]
      exact ⟨fun h => mul_neg_of_pos_of_neg hfacpos h,
        fun h => by rw [h,mul_zero], fun h => by linarith⟩
    · rw [hline (lt_of_not_ge hzn), hm₁]
      exact ⟨fun h => by linarith, fun h => by rw [h,sub_self,mul_zero],
        fun h => by linarith⟩
  · have hm₀ : m₀ < 0 := div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (sub_pos.mpr hgt)) (by positivity)
    have hm₁ : m₁ < 0 := div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hgt) (sub_pos.mpr hS)) (by norm_num)
    rw [targetMinimum, if_neg (not_le.mpr hgt)]
    change (z < m₀ → _) ∧ (z = m₀ → _) ∧ (m₀ < z → _)
    by_cases hzn : z ≤ 0
    · rw [hfactor hzn]
      exact ⟨fun h => mul_neg_of_pos_of_neg hfacpos (sub_neg.mpr h),
        fun h => by rw [h,sub_self,mul_zero],
        fun h => mul_pos hfacpos (sub_pos.mpr h)⟩
    · rw [hline (lt_of_not_ge hzn)]
      exact ⟨fun h => by linarith, fun h => by linarith, fun h => by linarith⟩

private theorem targetDerivative_plateau {S a z : ℝ} (hz : z ≤ -a) :
    targetDerivative S a z = 0 := if_pos hz

private theorem targetDerivative_convex_formula {S a z : ℝ} (ha : 0 < a) (hz : -a ≤ z) :
    targetDerivative S a z =
      (1-S)*(a-1+2*z) + ((1-S)*(a+1)/a^2)*relu (-z)^2 + 2*S*relu z := by
  rcases hz.eq_or_lt with h | h
  · rw [← h, targetDerivative_plateau le_rfl]
    simp only [relu, neg_neg, max_eq_right ha.le, max_eq_left (neg_nonpos.mpr ha.le)]
    field_simp [ha.ne']
    ring
  · by_cases hn : z ≤ 0
    · simp only [targetDerivative, if_neg (not_le.mpr h), if_pos hn, relu,
        max_eq_left hn, max_eq_right (neg_nonneg.mpr hn)]
      ring
    · have hp := lt_of_not_ge hn
      simp only [targetDerivative, if_neg (not_le.mpr h), if_neg hn, relu,
        max_eq_right hp.le, max_eq_left (neg_nonpos.mpr hp.le)]
      ring

private theorem convex_relu_mul (u : ℝ) : ConvexOn ℝ univ (fun z : ℝ => relu (u*z)) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy c d hc hd hcd
  simp only [relu, smul_eq_mul]
  apply max_le
  · exact add_nonneg (mul_nonneg hc (le_max_left _ _)) (mul_nonneg hd (le_max_left _ _))
  · have h₁ := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (u*x)) hc
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (u*y)) hd
    linarith only [h₁,h₂]

theorem targetDerivative_convex {S a : ℝ} (hS : 0 ≤ S) (hS' : S < 1) (ha : 0 < a) :
    ContinuousOn (targetDerivative S a) (Ici (-a)) ∧
    ConvexOn ℝ (Ici (-a)) (targetDerivative S a) ∧
    StrictConvexOn ℝ (Icc (-a) 0) (targetDerivative S a) := by
  let b : ℝ := (1-S)*(a+1)/a^2
  let f : ℝ → ℝ := fun x => (1-S)*(a-1+2*x) + b*relu (-x)^2 + 2*S*relu x
  have hform : EqOn (targetDerivative S a) f (Ici (-a)) :=
    fun _ hx => targetDerivative_convex_formula ha hx
  have hc : Continuous f := by dsimp [f]; unfold relu; fun_prop
  have hb : 0 < b := div_pos (mul_pos (sub_pos.mpr hS') (by positivity)) (sq_pos_of_pos ha)
  have hbase : ConvexOn ℝ univ (fun x : ℝ => (1-S)*(a-1+2*x)) := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy c d hci hdi hs
    simp only [smul_eq_mul]
    rw [show d = 1-c by linarith]
    exact le_of_eq (by ring)
  have hminus : ConvexOn ℝ univ (fun x : ℝ => relu (-x)) := by
    simpa only [neg_one_mul] using convex_relu_mul (-1)
  have hplus : ConvexOn ℝ univ relu := by simpa only [one_mul] using convex_relu_mul 1
  have hsq := hminus.pow (fun x hx => show 0 ≤ relu (-x) from le_max_left _ _) 2
  have hfun : ConvexOn ℝ univ f := by
    simpa only [Pi.add_apply, smul_eq_mul, f] using
      (hbase.add (hsq.smul hb.le)).add (hplus.smul (show 0 ≤ 2*S by positivity))
  refine ⟨hc.continuousOn.congr hform, (hfun.subset (subset_univ _) (convex_Ici _)).congr
    (fun x hx => (hform hx).symm), ?_⟩
  have hp (x : ℝ) (hx : x ∈ Icc (-a) 0) :
      targetDerivative S a x = (1-S)*(a-1+2*x)+b*x^2 := by
    rw [targetDerivative_convex_formula ha hx.1]
    simp only [relu, max_eq_right (neg_nonneg.mpr hx.2), max_eq_left hx.2]
    dsimp [b]
    ring
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy c d hc' hd' hsum
  have hmem : c*x+d*y ∈ Icc (-a) 0 := by
    simpa only [smul_eq_mul] using (convex_Icc (-a) 0 hx hy hc'.le hd'.le hsum)
  simp only [smul_eq_mul]
  rw [hp _ hmem, hp _ hx, hp _ hy]
  have hid :
      c*((1-S)*(a-1+2*x)+b*x^2)+d*((1-S)*(a-1+2*y)+b*y^2) -
        ((1-S)*(a-1+2*(c*x+d*y))+b*(c*x+d*y)^2) = b*c*d*(x-y)^2 := by
    rw [show d = 1-c by linarith]
    ring
  exact sub_pos.mp (hid.symm ▸ mul_pos (mul_pos (mul_pos hb hc') hd')
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)))


private theorem targetRisk_dead {S a z : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (ha : 0 < a)
    (hz : z ≤ -a) : targetRisk S a z = (1-S)/3 := by
  rw [targetRisk_moments hS hS' ha.ne']
  simp only [intervalMoment, weightedIntervalMoment, relu,
    max_eq_left (by linarith : a+z ≤ 0), max_eq_left (by linarith : z ≤ 0)]
  ring

/-- At a live positive-cross row optimum, a negative cross admits a bias with
no greater risk, and strictly smaller risk if the original bias is negative. -/
theorem rowRisk_compare_at_positive_min {S a c b : ℝ}
    (hS : 0 < S) (hS' : S < 1) (ha : 0 < a) (hc : 0 < c) (hlive : -a < b+c)
    (hmin : ∀ d, rowRisk S a c b ≤ rowRisk S a c d) :
    ∃ d, rowRisk S a (-c) d ≤ rowRisk S a c b ∧
      (b < 0 → rowRisk S a (-c) d < rowRisk S a c b) := by
  let m := targetMinimum S a
  let F := targetRisk S a
  let G := targetDerivative S a
  have hm : -a < m := targetMinimum_after_clipping hS'.le ha
  have hF := targetRisk_continuous hS.le hS'.le ha
  have hD := hasDerivAt_targetRisk hS.le hS'.le ha
  have hC := targetDerivative_convex hS.le hS' ha
  have hflat : ∀ z ≤ -a, F z = F (-a) := fun z hz => by
    dsimp [F]
    rw [targetRisk_dead hS.le hS'.le ha hz, targetRisk_dead hS.le hS'.le ha le_rfl]
  have hneg : ∀ z, G z < 0 → -a < z ∧ z < m := by
    intro z h
    have hz : -a < z := by
      by_contra! hn
      exact (ne_of_lt h) (targetDerivative_plateau hn)
    have hs := targetSlope_signs hS' ha hz
    refine ⟨hz, ?_⟩
    rcases lt_trichotomy z m with hlt | he | hgt
    · exact hlt
    · exact False.elim ((ne_of_lt h) (hs.2.1 he))
    · exact False.elim ((not_lt_of_ge (hs.2.2 hgt).le) h)
  have hzero : ∀ z, G z = 0 → z ≤ -a ∨ z = m := by
    intro z h
    by_cases hz : z ≤ -a
    · exact Or.inl hz
    · have hs := targetSlope_signs hS' ha (lt_of_not_ge hz)
      right
      rcases lt_trichotomy z m with hlt | he | hgt
      · exact False.elim ((ne_of_lt (hs.1 hlt)) h)
      · exact he
      · exact False.elim ((hs.2.2 hgt).ne' h)
  have hpos : ∀ z > m, 0 < G z := fun z hz => (targetSlope_signs hS' ha (hm.trans hz)).2.2 hz
  have hdown : StrictAntiOn F (Icc (-a) m) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hF.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hD x).deriv]
    exact (targetSlope_signs hS' ha hx.1).1 hx.2
  have hup : StrictMonoOn F (Ici m) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hF.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    rw [(hD x).deriv]
    exact hpos x hx
  have hover (l r : ℝ) (hl : -a < l) (hlm : l < m) (hr : m < r) (he : F r = F l) :=
    overhang_of_convex_derivative hD hC.1 hC.2.1 hC.2.2
      (fun _ hz => targetDerivative_plateau hz) hpos hl hlm hr he
  have hforms (z : ℝ) := rowRisk_interval_forms hS.le hS'.le hc a z hF
  have hmin' (d : ℝ) : nuisancePlus F S c b ≤ nuisancePlus F S c d := by
    rw [← (hforms b).1, ← (hforms d).1]
    exact hmin d
  obtain ⟨d, hd, hs⟩ := nuisance_comparison_of_shape hS hS' hc hm hF hD hflat hneg hzero hpos
    hdown hup hover hlive hmin'
  exact ⟨d, by simpa only [(hforms d).2, (hforms b).1] using hd,
    fun hb => by simpa only [(hforms d).2, (hforms b).1] using hs hb⟩

private theorem rowRisk_nonneg (S a c b : ℝ) : 0 ≤ rowRisk S a c b := by
  unfold rowRisk
  exact integral_nonneg fun _ => sq_nonneg _

private theorem positive_rowRisk_dead {S a c b : ℝ}
    (hS : 0 ≤ S) (hS' : S ≤ 1) (ha : 0 < a) (hc : 0 < c) (hb : b+c ≤ -a) :
    rowRisk S a c b = (1-S)/3 := by
  have hF := targetRisk_continuous hS hS' ha
  rw [(rowRisk_interval_forms hS hS' hc a b hF).1, nuisancePlus,
    targetRisk_dead hS hS' ha (by linarith : b ≤ -a)]
  have he : (∫ z in b..(b+c), targetRisk S a z) = ∫ z in b..(b+c), (1-S)/3 := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (le_add_of_nonneg_right hc.le)] at hz
    exact targetRisk_dead hS hS' ha (hz.2.trans hb)
  rw [he, intervalIntegral.integral_const]
  simp only [add_sub_cancel_left, smul_eq_mul]
  field_simp [hc.ne']
  ring


private theorem objective_le_pure_of_global {S I penalty w₁ w₂ b₁ b₂ : ℝ}
    (hS : 0 ≤ S) (hS' : S ≤ 1)
    (hmin : GloballyMinimizes S I penalty w₁ w₂ b₁ b₂) :
    objective S I penalty w₁ w₂ b₁ b₂ ≤ min 1 I * variance S := by
  have hp := MAIS.O51Global.pure_objectives hS hS' I penalty
  rcases le_total 1 I with h | h
  · rw [min_eq_left h, one_mul, ← hp.2]
    exact hmin 0 1 ((1-S)/2) 0
  · rw [min_eq_right h, ← hp.1]
    exact hmin 1 0 0 ((1-S)/2)

private theorem affine_positive_cross_above_pure {S I penalty w₁ w₂ b₁ b₂ : ℝ}
    (hS : 0 ≤ S) (hS' : S ≤ 1) (hI : 0 < I) (hpen : 0 < penalty)
    (hc : 0 < w₁*w₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    min 1 I * variance S < objective S I penalty w₁ w₂ b₁ b₂ := by
  let c := w₁*w₂
  let L₁ := rowRisk S (w₁^2) c b₁
  let L₂ := rowRisk S (w₂^2) c b₂
  have hv : 0 ≤ variance S := by
    unfold variance
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hS') (by linarith)) (by norm_num)
  have hc₀ : 0 ≤ c := hc.le
  have hL₁ := rowRisk_nonnegative_affine hS hS' (sq_nonneg w₁) hc₀ hb₁
  have hL₂ := rowRisk_nonnegative_affine hS hS' (sq_nonneg w₂) hc₀ hb₂
  have hid : ((w₁^2-1)^2+c^2)+((w₂^2-1)^2+c^2) = 1+(w₁^2+w₂^2-1)^2 := by
    dsimp [c]
    ring
  have hunw : variance S ≤ L₁+L₂ := by
    dsimp [L₁,L₂]
    rw [hL₁,hL₂]
    linarith [congrArg (fun x => variance S*x) hid,
      mul_nonneg hv (sq_nonneg (w₁^2+w₂^2-1)),
      sq_nonneg (b₁+(w₁^2-1+c)*featureMean S),
      sq_nonneg (b₂+(w₂^2-1+c)*featureMean S)]
  have htask : min 1 I * variance S ≤ L₁+I*L₂ := by
    calc
      _ ≤ min 1 I * (L₁+L₂) := mul_le_mul_of_nonneg_left hunw (le_min zero_le_one hI.le)
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add
          (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) I)
             (rowRisk_nonneg S (w₁^2) c b₁)))
          (mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) I) (rowRisk_nonneg S (w₂^2) c b₂))
  have hp : 0 < 2 * penalty * c^2 := mul_pos (by positivity) (sq_pos_of_pos hc)
  change _ < L₁ + I * L₂ + 2 * penalty*c^2
  linarith

/-- Every mixed global minimizer of the original tied ReLU loss with positive
importance, interior sparsity and positive penalty has opposite weight signs. -/
theorem mixed_global_negative_cross {S I penalty w₁ w₂ b₁ b₂ : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) (hpen : 0 < penalty)
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hmin : GloballyMinimizes S I penalty w₁ w₂ b₁ b₂) :
    w₁*w₂ < 0 := by
  by_contra! hn
  have hc : 0 < w₁*w₂ := lt_of_le_of_ne hn ((mul_ne_zero hw₁ hw₂).symm)
  let c := w₁*w₂
  let a₁ := w₁^2
  let a₂ := w₂^2
  have ha₁ : 0 < a₁ := sq_pos_of_ne_zero hw₁
  have ha₂ : 0 < a₂ := sq_pos_of_ne_zero hw₂
  have hE := objective_le_pure_of_global hS.le hS'.le hmin
  have hv : 0 ≤ variance S := by
    unfold variance
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hS'.le) (by linarith)) (by norm_num)
  have hv' : variance S < (1-S)/3 := by
    unfold variance
    nlinarith [sq_pos_of_pos (sub_pos.mpr hS')]
  have hB₁ : min 1 I * variance S < (1-S)/3 :=
    lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) I) hv) hv'
  have hB₂ : min 1 I * variance S < I*((1-S)/3) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) I) hv)
      (mul_lt_mul_of_pos_left hv' hI)
  have hp : 0 ≤ 2*penalty*c^2 := by positivity
  have hE' : rowRisk S a₁ c b₁ + I*rowRisk S a₂ c b₂ + 2*penalty*c^2 ≤
      min 1 I * variance S := hE
  have hlive₁ : -a₁ < b₁+c := by
    by_contra! hb
    rw [positive_rowRisk_dead hS.le hS'.le ha₁ hc hb] at hE'
    linarith [mul_nonneg hI.le (rowRisk_nonneg S a₂ c b₂)]
  have hlive₂ : -a₂ < b₂+c := by
    by_contra! hb
    rw [positive_rowRisk_dead hS.le hS'.le ha₂ hc hb] at hE'
    linarith [rowRisk_nonneg S a₁ c b₁]
  have hmin₁ (d : ℝ) : rowRisk S a₁ c b₁ ≤ rowRisk S a₁ c d := by
    have h := hmin w₁ w₂ d b₂
    unfold objective at h
    dsimp [a₁,c]
    linarith
  have hmin₂ (d : ℝ) : rowRisk S a₂ c b₂ ≤ rowRisk S a₂ c d := by
    have h := hmin w₁ w₂ b₁ d
    unfold objective at h
    apply (mul_le_mul_iff_of_pos_left hI).mp
    dsimp [a₂,c]
    linarith
  obtain ⟨d₁, hd₁, hd₁s⟩ := rowRisk_compare_at_positive_min hS hS' ha₁ hc hlive₁ hmin₁
  obtain ⟨d₂, hd₂, hd₂s⟩ := rowRisk_compare_at_positive_min hS hS' ha₂ hc hlive₂ hmin₂
  have hflip : rowRisk S a₁ c b₁ + I*rowRisk S a₂ c b₂ + 2*penalty*c^2 ≤
      rowRisk S a₁ (-c) d₁ + I*rowRisk S a₂ (-c) d₂ + 2*penalty*c^2 := by
    simpa only [objective, neg_sq, neg_mul, a₁,a₂,c] using hmin (-w₁) w₂ d₁ d₂
  by_cases hb₁ : b₁ < 0
  · linarith [hd₁s hb₁, mul_le_mul_of_nonneg_left hd₂ hI.le]
  by_cases hb₂ : b₂ < 0
  · linarith [mul_lt_mul_of_pos_left (hd₂s hb₂) hI]
  exact (not_lt_of_ge hE) (affine_positive_cross_above_pure hS.le hS'.le hI hpen hc
    (le_of_not_gt hb₁) (le_of_not_gt hb₂))

#print axioms rowRisk_compare_at_positive_min
#print axioms mixed_global_negative_cross

end

end MAIS.O51Sign
