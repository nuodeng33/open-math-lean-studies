module

public import MAISSelectionRelativeFlow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Scalar rate and slow time for the resonant O5 radial equation. -/

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace MAIS.SelectionSlowTime

private theorem ae_ne (a : ℝ) : ∀ᵐ t : ℝ, t ≠ a := by
  simp [ae_iff]

/-- Localize the Lipschitz FTC by extending a function constantly at both
endpoints. The derivative is prescribed almost everywhere in the interior. -/
theorem integral_eq_sub_of_lipschitzOn {f D : ℝ → ℝ} {K : ℝ≥0} {a b : ℝ}
    (hab : a ≤ b) (hlip : LipschitzOnWith K f (Icc a b))
    (hD : ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt f (D t) t) :
    IntervalIntegrable D volume a b ∧ (∫ t in a..b, D t) = f b - f a := by
  let q (t : ℝ) := f (projIcc a b hab t)
  have hqLip : LipschitzWith K q := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hProj := (LipschitzWith.projIcc hab).dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at hProj
    exact (hlip.dist_le_mul _ (projIcc a b hab x).2 _ (projIcc a b hab y).2).trans
      (mul_le_mul_of_nonneg_left hProj K.coe_nonneg)
  have heq {t : ℝ} (ht : t ∈ Ioo a b) : q =ᶠ[𝓝 t] f := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    simp [q, projIcc_of_mem hab (Ioo_subset_Icc_self hu)]
  have hqDiff : ∀ᵐ t : ℝ, DifferentiableAt ℝ q t := by
    filter_upwards [hD, ae_ne a, ae_ne b] with t ht hta htb
    rcases lt_or_gt_of_ne hta with htleft | htleft
    · have hconst : q =ᶠ[𝓝 t] fun _ => f a := by
        filter_upwards [Iio_mem_nhds htleft] with u hu
        simp [q, projIcc_of_le_left hab (mem_Iio.mp hu).le]
      exact ((hasDerivAt_const t (f a)).congr_of_eventuallyEq hconst).differentiableAt
    · rcases lt_or_gt_of_ne htb with htright | htright
      · exact ((ht ⟨htleft, htright⟩).congr_of_eventuallyEq (heq ⟨htleft, htright⟩)).differentiableAt
      · have hconst : q =ᶠ[𝓝 t] fun _ => f b := by
          filter_upwards [Ioi_mem_nhds htright] with u hu
          simp [q, projIcc_of_right_le hab (mem_Ioi.mp hu).le]
        exact ((hasDerivAt_const t (f b)).congr_of_eventuallyEq hconst).differentiableAt
  have hFTC := SelectionRelativeFlow.lipschitz_integral_deriv_eq_sub hqLip hqDiff hab
  have hEqD : deriv q =ᵐ[volume.restrict (Ioc a b)] D := by
    filter_upwards [ae_restrict_of_ae hD, ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (ae_ne b)] with t ht hmem htb
    have hinner : t ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩
    exact ((ht hinner).congr_of_eventuallyEq (heq hinner)).deriv
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hFTC.1.1.congr hEqD), ?_⟩
  calc
    (∫ t in a..b, D t) = ∫ t in a..b, deriv q t := by
      simp only [intervalIntegral.integral_of_le hab]
      exact integral_congr_ae hEqD.symm
    _ = f b - f a := by simpa [q] using hFTC.2

private theorem lipschitzOnWith_inv_Ici {m : ℝ} (hm : 0 < m) :
    LipschitzOnWith ⟨(m ^ 2)⁻¹, inv_nonneg.mpr (sq_nonneg m)⟩ (fun x : ℝ => x⁻¹) (Ici m) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hxpos : 0 < x := hm.trans_le hx
  have hypos : 0 < y := hm.trans_le hy
  have hden : m ^ 2 ≤ x * y := by
    simpa only [pow_two] using mul_le_mul hx hy hm.le hxpos.le
  have hdiff : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by
    field_simp
  simp only [Real.dist_eq, hdiff, abs_div, abs_of_pos (mul_pos hxpos hypos),
    abs_sub_comm y x]
  change |x - y| / (x * y) ≤ (m ^ 2)⁻¹ * |x - y|
  rw [mul_comm ((m ^ 2)⁻¹), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hm 2) hden

/-- On a compact positive part of the tail, the reciprocal solves the
integrated equation with rate `A`. -/
theorem integral_rate_eq_reciprocal_sub {s A : ℝ → ℝ} {a b : ℝ} {K : ℝ≥0}
    (hab : a ≤ b) (hlip : LipschitzOnWith K s (Icc a b))
    (hs : ∀ t ∈ Icc a b, 0 < s t)
    (hder : ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt s (-(s t)^2 * A t) t) :
    IntervalIntegrable A volume a b ∧ (∫ t in a..b, A t) = (s b)⁻¹ - (s a)⁻¹ := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩ hlip.continuousOn
  have hinv := (lipschitzOnWith_inv_Ici (hs t₀ ht₀)).comp hlip (fun _ ht => hmin ht)
  apply integral_eq_sub_of_lipschitzOn hab hinv
  filter_upwards [hder] with t ht
  intro ht'
  have hn : s t ≠ 0 := (hs t (Ioo_subset_Icc_self ht')).ne'
  have h := (ht ht').inv hn
  convert h using 1
  · rfl
  · field_simp

/-- The radius squared is bounded by reciprocals of affine functions of time. -/
theorem reciprocal_affine_bounds {s A : ℝ → ℝ} {a b c C : ℝ} {K : ℝ≥0}
    (hab : a ≤ b) (hc : 0 < c) (hC : 0 < C)
    (hlip : LipschitzOnWith K s (Icc a b)) (hs : ∀ t ∈ Icc a b, 0 < s t)
    (hder : ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt s (-(s t)^2 * A t) t)
    (hA : ∀ᵐ t ∂volume.restrict (Icc a b), c ≤ A t ∧ A t ≤ C) :
    ((s a)⁻¹ + C * (b - a))⁻¹ ≤ s b ∧ s b ≤ ((s a)⁻¹ + c * (b - a))⁻¹ := by
  have ha := hs a (left_mem_Icc.mpr hab)
  have hb := hs b (right_mem_Icc.mpr hab)
  obtain ⟨hint, heq⟩ := integral_rate_eq_reciprocal_sub hab hlip hs hder
  have hlo := intervalIntegral.integral_mono_ae_restrict hab (intervalIntegrable_const (c := c))
    hint (hA.mono fun _ h => h.1)
  have hhi := intervalIntegral.integral_mono_ae_restrict hab hint (intervalIntegrable_const (c := C))
    (hA.mono fun _ h => h.2)
  rw [heq, intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hlo hhi
  have hpos (k : ℝ) (hk : 0 < k) : 0 < (s a)⁻¹ + k * (b - a) :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr ha) (mul_nonneg hk.le (sub_nonneg.mpr hab))
  constructor
  · simpa only [inv_inv] using (inv_le_inv₀ (hpos C hC) (inv_pos.mpr hb)).mpr
      (by linarith : (s b)⁻¹ ≤ (s a)⁻¹ + C * (b - a))
  · simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hb) (hpos c hc)).mpr
      (by linarith : (s a)⁻¹ + c * (b - a) ≤ (s b)⁻¹)

/-- Local Lipschitz regularity follows from the integral formulation of the
radial equation with a locally bounded coefficient. -/
theorem lipschitzOnWith_of_integral_radius {s A : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C) (hA : ∀ᵐ t ∂volume.restrict (Icc a b), ‖A t‖ ≤ C)
    (hint : IntervalIntegrable (fun t => -(s t)^2 * A t) volume a b)
    (heq : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      s y - s x = ∫ t in x..y, -(s t)^2 * A t) :
    ∃ K : ℝ≥0, LipschitzOnWith K s (Icc a b) := by
  have hprimitive := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rw [uIcc_of_le hab] at hprimitive
  have hcont : ContinuousOn s (Icc a b) := ((continuousOn_const (c := s a)).add hprimitive).congr
    (fun t ht => by
      change s t = s a + ∫ x in a..t, -(s x)^2 * A x
      linarith [heq a (left_mem_Icc.mpr hab) t ht ht.1])
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hcont.norm
  let K : ℝ≥0 := ⟨‖s t₀‖ ^ 2 * C, mul_nonneg (sq_nonneg _) hC⟩
  have hVel : ∀ᵐ t ∂volume, t ∈ Icc a b → ‖-(s t)^2 * A t‖ ≤ (K : ℝ) := by
    filter_upwards [ae_imp_of_ae_restrict hA] with t ht
    intro hmem
    rw [norm_mul, norm_neg, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hmax hmem) 2) (ht hmem)
      (norm_nonneg _) (sq_nonneg _)
  have hordered (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      dist (s x) (s y) ≤ (K : ℝ) * dist x y := by
    have hsub : uIoc x y ⊆ Icc a b := by
      rw [uIoc_of_le hxy]
      exact fun _ ht => ⟨hx.1.trans ht.1.le, ht.2.trans hy.2⟩
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (hVel.mono fun _ ht hmem => ht (hsub hmem))
    rw [← heq x hx y hy hxy, Real.norm_eq_abs] at hbound
    simpa only [Real.dist_eq, abs_sub_comm (s x) (s y), abs_sub_comm x y] using hbound
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rcases le_total x y with hxy | hyx
  · exact hordered x hx y hy hxy
  · simpa only [dist_comm (s y) (s x), dist_comm y x] using hordered y hy x hx hyx

noncomputable def slowClock (s : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ t in a..b, s t

/-- The slow clock has derivative equal to the radius squared at interior times. -/
theorem hasDerivAt_slowClock {s : ℝ → ℝ} {a t : ℝ} (ht : a < t)
    (hcont : ∀ b, a ≤ b → ContinuousOn s (Icc a b)) :
    HasDerivAt (slowClock s a) (s t) t := by
  have hmem : t ∈ Ioo a (t + 1) := ⟨ht, lt_add_one t⟩
  have hc := hcont (t + 1) (ht.trans hmem.2).le
  have hlocal := hc.mono Ioo_subset_Icc_self
  exact intervalIntegral.integral_hasDerivAt_right
    ((hcont t ht.le).intervalIntegrable_of_Icc ht.le)
    (hlocal.stronglyMeasurableAtFilter isOpen_Ioo t hmem)
    (hlocal.continuousAt (isOpen_Ioo.mem_nhds hmem))

private theorem integral_inv_affine {p k a b : ℝ} (hp : 0 < p) (hk : 0 < k) (hab : a ≤ b) :
    IntervalIntegrable (fun t => (p + k * (t - a))⁻¹) volume a b ∧
      (∫ t in a..b, (p + k * (t - a))⁻¹) = Real.log ((p + k * (b - a)) / p) / k := by
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < p + k * (t - a) :=
    add_pos_of_pos_of_nonneg hp (mul_nonneg hk.le (sub_nonneg.mpr ht.1))
  have haffine : Continuous (fun t : ℝ => p + k * (t - a)) := by fun_prop
  have hcont := haffine.continuousOn.inv₀ (fun t ht => (hpos t ht).ne')
  have hint : IntervalIntegrable (fun t => (p + k * (t - a))⁻¹) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  refine ⟨hint, ?_⟩
  have hD (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun t => Real.log (p + k * (t - a)) / k) ((p + k * (t - a))⁻¹) t := by
    rw [uIcc_of_le hab] at ht
    have hlin : HasDerivAt (fun x : ℝ => p + k * (x - a)) k t := by
      simpa using (((hasDerivAt_id t).sub_const a).const_mul k).const_add p
    simpa [Function.comp_def, mul_div_cancel_right₀ _ hk.ne'] using
      (((Real.hasDerivAt_log (hpos t ht).ne').comp t hlin).div_const k)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hint,
    Real.log_div (hpos b (right_mem_Icc.mpr hab)).ne' hp.ne', sub_div]
  simp

/-- Explicit logarithmic lower and upper bounds for elapsed slow time. -/
theorem slowClock_log_bounds {s : ℝ → ℝ} {p c C a b : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hC : 0 < C) (hab : a ≤ b) (hint : IntervalIntegrable s volume a b)
    (hbound : ∀ t ∈ Icc a b, (p + C * (t - a))⁻¹ ≤ s t ∧ s t ≤ (p + c * (t - a))⁻¹) :
    Real.log ((p + C * (b - a)) / p) / C ≤ slowClock s a b ∧
      slowClock s a b ≤ Real.log ((p + c * (b - a)) / p) / c := by
  obtain ⟨hIlo, hlo⟩ := integral_inv_affine hp hC hab
  obtain ⟨hIhi, hhi⟩ := integral_inv_affine hp hc hab
  exact ⟨hlo ▸ intervalIntegral.integral_mono_on hab hIlo hint (fun t ht => (hbound t ht).1),
    hhi ▸ intervalIntegral.integral_mono_on hab hint hIhi (fun t ht => (hbound t ht).2)⟩

/-- The slow clock is unbounded when the radius squared has the reciprocal
affine lower bound. -/
theorem slowClock_tendsto_atTop {s : ℝ → ℝ} {p c C a : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hC : 0 < C)
    (hint : ∀ b, a ≤ b → IntervalIntegrable s volume a b)
    (hbound : ∀ t, a ≤ t → (p + C * (t - a))⁻¹ ≤ s t ∧ s t ≤ (p + c * (t - a))⁻¹) :
    Tendsto (slowClock s a) atTop atTop := by
  have hlinear : Tendsto (fun t => p + C * (t - a)) atTop atTop := by
    simpa only [add_comm p, sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop p
      ((tendsto_atTop_add_const_right atTop (-a) tendsto_id).const_mul_atTop hC)
  have hlog := (Real.tendsto_log_atTop.comp (hlinear.atTop_div_const hp)).atTop_div_const hC
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [eventually_ge_atTop a] with t ht
  exact (slowClock_log_bounds hp hc hC ht (hint t ht) (fun u hu => hbound u hu.1)).1

/-- A continuous, positive radius squared gives a strictly increasing clock
on the tail. -/
theorem slowClock_strictMonoOn {s : ℝ → ℝ} {a : ℝ}
    (hcont : ∀ b, a ≤ b → ContinuousOn s (Icc a b)) (hs : ∀ t, a ≤ t → 0 < s t) :
    StrictMonoOn (slowClock s a) (Ici a) := by
  intro x hx y hy hxy
  have hContXY := (hcont y hy).mono (Icc_subset_Icc_left hx)
  have hIntAX : IntervalIntegrable s volume a x := (hcont x hx).intervalIntegrable_of_Icc hx
  have hIntXY : IntervalIntegrable s volume x y := hContXY.intervalIntegrable_of_Icc hxy.le
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, left_mem_Icc.mpr hxy.le⟩ hContXY
  have hcomparison := intervalIntegral.integral_mono_on hxy.le
    (intervalIntegrable_const (c := s t)) hIntXY (fun u hu => hmin hu)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hcomparison
  have hpositive := mul_pos (sub_pos.mpr hxy) (hs t (hx.trans ht.1))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hIntAX hIntXY
  change (∫ t in a..x, s t) < ∫ t in a..y, s t
  linarith

/-- Reciprocal affine bounds become exponential in the elapsed slow time. -/
theorem exponential_bounds_in_slowClock {s : ℝ → ℝ} {p c C a b : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hC : 0 < C) (hab : a ≤ b) (hint : IntervalIntegrable s volume a b)
    (hbound : ∀ t ∈ Icc a b, (p + C * (t - a))⁻¹ ≤ s t ∧ s t ≤ (p + c * (t - a))⁻¹) :
    p⁻¹ * Real.exp (-(C * slowClock s a b)) ≤ s b ∧
      s b ≤ p⁻¹ * Real.exp (-(c * slowClock s a b)) := by
  have hpos (k : ℝ) (hk : 0 < k) : 0 < (p + k * (b - a)) / p :=
    div_pos (add_pos_of_pos_of_nonneg hp (mul_nonneg hk.le (sub_nonneg.mpr hab))) hp
  obtain ⟨hlo, hhi⟩ := slowClock_log_bounds hp hc hC hab hint hbound
  have hLoExp : (p + C * (b - a)) / p ≤ Real.exp (C * slowClock s a b) :=
    (Real.log_le_iff_le_exp (hpos C hC)).mp (by simpa [mul_comm C] using (div_le_iff₀ hC).mp hlo)
  have hHiExp : Real.exp (c * slowClock s a b) ≤ (p + c * (b - a)) / p :=
    (Real.le_log_iff_exp_le (hpos c hc)).mp (by simpa [mul_comm c] using (le_div_iff₀ hc).mp hhi)
  have hr (k : ℝ) : p⁻¹ * ((p + k * (b - a)) / p)⁻¹ = (p + k * (b - a))⁻¹ := by
    rw [inv_div, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  have hb := hbound b (right_mem_Icc.mpr hab)
  constructor
  · rw [Real.exp_neg]
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ (hpos C hC) hLoExp) (inv_nonneg.mpr hp.le)).trans
      (by simpa only [hr] using hb.1)
  · rw [Real.exp_neg]
    refine hb.2.trans ?_
    rw [← hr c]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) hHiExp) (inv_nonneg.mpr hp.le)

/-- Resonant radial rates from a positive tail solution, expressed by its
locally integrable velocity and its almost-everywhere derivative. -/
theorem slowClock_of_integral_radius {s A : ℝ → ℝ} {a c C : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hs : ∀ t, a ≤ t → 0 < s t)
    (hA : ∀ᵐ t : ℝ, a ≤ t → c ≤ A t ∧ A t ≤ C)
    (hder : ∀ᵐ t : ℝ, a < t → HasDerivAt s (-(s t)^2 * A t) t)
    (hint : ∀ x y, a ≤ x → x ≤ y → IntervalIntegrable (fun t => -(s t)^2 * A t) volume x y ∧
      s y - s x = ∫ t in x..y, -(s t)^2 * A t) :
    Tendsto (slowClock s a) atTop atTop ∧ StrictMonoOn (slowClock s a) (Ici a) ∧
      ∀ b, a ≤ b → ((∫ t in a..b, A t) = (s b)⁻¹ - (s a)⁻¹) ∧
        ((s a)⁻¹ + C * (b - a))⁻¹ ≤ s b ∧ s b ≤ ((s a)⁻¹ + c * (b - a))⁻¹ ∧
        s a * Real.exp (-(C * slowClock s a b)) ≤ s b ∧
        s b ≤ s a * Real.exp (-(c * slowClock s a b)) := by
  have hlocal (b : ℝ) : ∀ᵐ t ∂volume.restrict (Icc a b), c ≤ A t ∧ A t ≤ C := by
    filter_upwards [ae_restrict_of_ae hA, ae_restrict_mem measurableSet_Icc] with t ht hmem
    exact ht hmem.1
  have hlip (b : ℝ) (hb : a ≤ b) : ∃ K : ℝ≥0, LipschitzOnWith K s (Icc a b) := by
    refine lipschitzOnWith_of_integral_radius hb hC.le ?_ (hint a b le_rfl hb).1
      (fun x hx y _ hxy => (hint x y hx.1 hxy).2)
    exact (hlocal b).mono fun t ht => by simpa [Real.norm_of_nonneg (hc.le.trans ht.1)] using ht.2
  have hcont (b : ℝ) (hb : a ≤ b) : ContinuousOn s (Icc a b) :=
    (hlip b hb).choose_spec.continuousOn
  have hder' (b : ℝ) : ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt s (-(s t)^2 * A t) t :=
    hder.mono fun _ h ht => h ht.1
  have hrate (b : ℝ) (hb : a ≤ b) := reciprocal_affine_bounds hb hc hC (hlip b hb).choose_spec
    (fun t ht => hs t ht.1) (hder' b) (hlocal b)
  have hs_int (b : ℝ) (hb : a ≤ b) : IntervalIntegrable s volume a b :=
    (hcont b hb).intervalIntegrable_of_Icc hb
  have hpa := inv_pos.mpr (hs a le_rfl)
  refine ⟨slowClock_tendsto_atTop hpa hc hC hs_int hrate, slowClock_strictMonoOn hcont hs, ?_⟩
  intro b hb
  have hrecip := (integral_rate_eq_reciprocal_sub hb (hlip b hb).choose_spec
    (fun t ht => hs t ht.1) (hder' b)).2
  have hexp := exponential_bounds_in_slowClock hpa hc hC hb (hs_int b hb)
    (fun t ht => hrate t ht.1)
  exact ⟨hrecip, (hrate b hb).1, (hrate b hb).2, by simpa only [inv_inv] using hexp⟩

#print axioms integral_eq_sub_of_lipschitzOn
#print axioms integral_rate_eq_reciprocal_sub
#print axioms reciprocal_affine_bounds
#print axioms lipschitzOnWith_of_integral_radius
#print axioms hasDerivAt_slowClock
#print axioms slowClock_log_bounds
#print axioms slowClock_tendsto_atTop
#print axioms slowClock_strictMonoOn
#print axioms exponential_bounds_in_slowClock
#print axioms slowClock_of_integral_radius

end MAIS.SelectionSlowTime
