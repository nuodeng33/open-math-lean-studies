module

public import MAISPhaseSymmetry
public import MAISO51LocalBoundary

@[expose] public section

/-!
# O51: scale reduction and critical-penalty comparisons

The scale calculation below uses the physical sparse-uniform objective from
MAIS.PhaseSymmetry. The threshold lemmas describe the optimized scale of a
mixed ray and what it means for that ray to beat or tie pure storage.
-/

open MeasureTheory Set
open scoped Interval
open MAIS.PhaseSymmetry

namespace MAIS.O51Global

noncomputable section

/-- The three moments in the quadratic loss along a normalized output ray. -/
def targetMoment (S : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, p.1 ^ 2 ∂featureLaw S

def crossMoment (S a c b : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, p.1 * relu (a * p.1 + c * p.2 + b) ∂featureLaw S

def predictionMoment (S a c b : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, relu (a * p.1 + c * p.2 + b) ^ 2 ∂featureLaw S

private theorem coordinate_support (S : ℝ) :
    ∀ᵐ x ∂AlignmentFrontier.coordinateLaw S, x ∈ Icc (0 : ℝ) 1 := by
  rw [AlignmentFrontier.coordinateLaw, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by simp) _,
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _⟩

private theorem law_support (S : ℝ) :
    ∀ᵐ p ∂featureLaw S, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
  filter_upwards [coordinate_support S] with x hx
  filter_upwards [coordinate_support S] with y hy
  exact ⟨hx, hy⟩

private theorem continuous_integrable {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Integrable f (featureLaw S) := by
  let := featureLaw_probability hS hS'
  have h := hf.continuousOn.integrableOn_compact (μ := featureLaw S)
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (law_support S)] at h

private theorem relu_mul_nonneg {s : ℝ} (hs : 0 ≤ s) (z : ℝ) :
    relu (s * z) = s * relu z := by
  unfold relu
  rcases le_total 0 z with hz | hz
  · rw [max_eq_right hz, max_eq_right (mul_nonneg hs hz)]
  · rw [max_eq_left hz, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hs hz), mul_zero]

/-- The squared reconstruction risk of one scaled row is exactly quadratic in scale. -/
theorem rowRisk_scale {S s : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (hs : 0 ≤ s)
    (a c b : ℝ) :
    rowRisk S (s * a) (s * c) (s * b) =
      targetMoment S - 2 * s * crossMoment S a c b + s ^ 2 * predictionMoment S a c b := by
  let f : ℝ × ℝ → ℝ := fun p => relu (a * p.1 + c * p.2 + b)
  unfold rowRisk
  unfold targetMoment crossMoment predictionMoment
  change _ = (∫ p, p.1 ^ 2 ∂featureLaw S) - 2 * s * (∫ p, p.1 * f p ∂featureLaw S) +
    s ^ 2 * (∫ p, f p ^ 2 ∂featureLaw S)
  have hf : Continuous f := by dsimp [f, relu]; fun_prop
  have ht : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) (featureLaw S) :=
    continuous_integrable hS hS' (by fun_prop)
  have hcross : Integrable (fun p : ℝ × ℝ => p.1 * f p) (featureLaw S) :=
    continuous_integrable hS hS' (by fun_prop)
  have hpred : Integrable (fun p : ℝ × ℝ => f p ^ 2) (featureLaw S) :=
    continuous_integrable hS hS' (by fun_prop)
  calc
    _ = ∫ p : ℝ × ℝ, (p.1 ^ 2 - (2 * s) * (p.1 * f p)) +
        s ^ 2 * f p ^ 2 ∂featureLaw S := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => by
        change (relu ((s * a) * p.1 + (s * c) * p.2 + s * b) - p.1) ^ 2 = _
        rw [show s * a * p.1 + s * c * p.2 + s * b =
          s * (a * p.1 + c * p.2 + b) by ring, relu_mul_nonneg hs]
        change (s * f p - p.1) ^ 2 = _
        ring
    _ = _ := by
      have ha := integral_add (ht.sub (hcross.const_mul (2 * s))) (hpred.const_mul (s ^ 2))
      have hb := integral_sub ht (hcross.const_mul (2 * s))
      simp only [Pi.sub_apply] at ha hb
      rw [ha, hb, integral_const_mul, integral_const_mul]

/-- The profiled energy of a mixed ray with normalized target moment, cross
moment, output moment, and squared cross magnitude. -/
def rayEnergy (C M D r penalty s : ℝ) : ℝ := C - 2 * s * M + s ^ 2 * (D + penalty * r)

/-- The opposite-sign chart uses the physical network weights and biases from the paper. -/
theorem objective_opposite_ray {S s : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (hs : 0 ≤ s)
    (I penalty t h k : ℝ) :
    objective S I penalty (Real.sqrt s) (-t * Real.sqrt s) (s * h) (s * t * k) =
      rayEnergy ((1 + I) * targetMoment S)
        (crossMoment S 1 (-t) h + I * crossMoment S (t ^ 2) (-t) (t * k))
        (predictionMoment S 1 (-t) h + I * predictionMoment S (t ^ 2) (-t) (t * k))
        (2 * t ^ 2) penalty s := by
  have hsq := Real.sq_sqrt hs
  unfold objective rayEnergy
  rw [hsq, show (-t * Real.sqrt s) ^ 2 = s * t ^ 2 by
      rw [mul_pow, hsq]; ring,
    show Real.sqrt s * (-t * Real.sqrt s) = s * (-t) by
      calc
        _ = Real.sqrt s ^ 2 * (-t) := by ring
        _ = _ := by rw [hsq],
    show s * t * k = s * (t * k) by ring]
  nth_rw 1 [← mul_one s]
  rw [rowRisk_scale hS hS' hs, rowRisk_scale hS hS' hs]
  ring

/-- Any competitive ray has a unique optimal positive scale when its cross moment
and its quadratic coefficient are positive. -/
theorem rayEnergy_completeSquare (C M D r penalty s : ℝ) (hA : D + penalty * r ≠ 0) :
    rayEnergy C M D r penalty s =
      C - M ^ 2 / (D + penalty * r) + (D + penalty * r) * (s - M / (D + penalty * r)) ^ 2 := by
  unfold rayEnergy
  field_simp
  ring

theorem rayEnergy_min_iff (C M D r penalty s : ℝ) (hA : 0 < D + penalty * r) :
    (∀ u : ℝ, rayEnergy C M D r penalty s ≤ rayEnergy C M D r penalty u) ↔
      s = M / (D + penalty * r) := by
  constructor
  · intro h
    specialize h (M / (D + penalty * r))
    rw [rayEnergy_completeSquare C M D r penalty s hA.ne',
      rayEnergy_completeSquare C M D r penalty (M / (D + penalty * r)) hA.ne',
      sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
    by_contra hne
    have hp : 0 < (D + penalty * r) * (s - M / (D + penalty * r)) ^ 2 :=
      mul_pos hA (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith
  · rintro rfl u
    rw [rayEnergy_completeSquare C M D r penalty _ hA.ne',
      rayEnergy_completeSquare C M D r penalty u hA.ne',
      sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    linarith [mul_nonneg hA.le (sq_nonneg (u - M / (D + penalty * r)))]

def rayCutoff (K M D r : ℝ) : ℝ := (M ^ 2 / K - D) / r

/-- A mixed ray has some positive scale beating pure precisely below its cutoff.
The denominator checks are the real inequalities used by the stationary-root selector. -/
theorem ray_strictly_beats_pure_iff (C K M D r penalty : ℝ)
    (hK : 0 < K) (hM : 0 < M) (hr : 0 < r) (hA : 0 < D + penalty * r) :
    (∃ s > 0, rayEnergy C M D r penalty s < C - K) ↔ penalty < rayCutoff K M D r := by
  have hcompare : C - M ^ 2 / (D + penalty * r) < C - K ↔ penalty < rayCutoff K M D r := by
    unfold rayCutoff
    rw [lt_div_iff₀ hr]
    constructor
    · intro h
      have hh : K < M ^ 2 / (D + penalty * r) := by linarith
      have hh' := (lt_div_iff₀ hA).mp hh
      have hh'' : D + penalty * r < M ^ 2 / K := (lt_div_iff₀ hK).mpr (by simpa [mul_comm] using hh')
      linarith
    · intro h
      have hh : D + penalty * r < M ^ 2 / K := by linarith
      have hh' := (lt_div_iff₀ hK).mp hh
      have hh'' : K < M ^ 2 / (D + penalty * r) := (lt_div_iff₀ hA).mpr (by simpa [mul_comm] using hh')
      linarith
  rw [← hcompare]
  constructor
  · rintro ⟨s, _, hs⟩
    rw [rayEnergy_completeSquare C M D r penalty s hA.ne'] at hs
    linarith [mul_nonneg hA.le (sq_nonneg (s - M / (D + penalty * r)))]
  · intro h
    refine ⟨M / (D + penalty * r), div_pos hM hA, ?_⟩
    rw [rayEnergy_completeSquare C M D r penalty _ hA.ne', sub_self, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero]
    exact h

/-- The only way a ray ties pure at its own cutoff is at its profiled scale. -/
theorem ray_at_cutoff_tie_iff (C K M D r s : ℝ)
    (hK : 0 < K) (hM : 0 < M) (hr : 0 < r) :
    rayEnergy C M D r (rayCutoff K M D r) s = C - K ↔ s = K / M := by
  have hA : D + rayCutoff K M D r * r = M ^ 2 / K := by
    unfold rayCutoff
    rw [div_mul_cancel₀ _ hr.ne']
    ring
  have hm : M ^ 2 / K ≠ 0 := (div_pos (sq_pos_of_pos hM) hK).ne'
  rw [rayEnergy_completeSquare C M D r _ s (by rw [hA]; exact hm), hA,
    show M ^ 2 / (M ^ 2 / K) = K by field_simp,
    show M / (M ^ 2 / K) = K / M by field_simp]
  constructor
  · intro h
    by_contra hne
    have hp : 0 < M ^ 2 / K * (s - K / M) ^ 2 :=
      mul_pos (div_pos (sq_pos_of_pos hM) hK) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith
  · rintro rfl
    ring

private theorem first_coordinate_integral {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ p : ℝ × ℝ, f p.1 ∂featureLaw S) =
      S * f 0 + (1 - S) * (∫ x in 0..1, f x) := by
  have hi : Integrable (fun p : ℝ × ℝ => f p.1) (featureLaw S) :=
    continuous_integrable hS hS' (hf.comp continuous_fst)
  have hμ : IsProbabilityMeasure (AlignmentFrontier.coordinateLaw S) := by
    constructor
    simp only [AlignmentFrontier.coordinateLaw, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
    rw [← ENNReal.ofReal_add hS (sub_nonneg.mpr hS')]
    norm_num
  rw [featureLaw, integral_prod _ hi]
  have hmass : (AlignmentFrontier.coordinateLaw S).real univ = 1 := by
    simp [measureReal_def]
  simp only [integral_const, hmass, smul_eq_mul, one_mul]
  have h0 : Integrable f (Measure.dirac (0 : ℝ)) :=
    integrable_dirac (by finiteness)
  have hu : Integrable f (volume.restrict (Icc (0 : ℝ) 1)) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  rw [AlignmentFrontier.coordinateLaw, integral_add_measure (h0.smul_measure ENNReal.ofReal_ne_top)
    (hu.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc,
    ENNReal.toReal_ofReal hS, ENNReal.toReal_ofReal (sub_nonneg.mpr hS'), smul_eq_mul, smul_eq_mul]

/-- The physical target second moment is the constant used by the phase diagram. -/
theorem targetMoment_eq {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    targetMoment S = (1 - S) / 3 := by
  unfold targetMoment
  rw [first_coordinate_integral (f := fun x => x ^ 2) hS hS' (by fun_prop), integral_pow]
  norm_num
  ring

/-- The constant prediction of a dropped feature pays variance plus squared mean error. -/
theorem dropped_row_risk {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (b : ℝ) :
    rowRisk S 0 0 b = variance S + (relu b - (1 - S) / 2) ^ 2 := by
  change (∫ p : ℝ × ℝ, (relu (0 * p.1 + 0 * p.2 + b) - p.1) ^ 2 ∂featureLaw S) = _
  simp only [zero_mul, add_zero, zero_add]
  rw [first_coordinate_integral (f := fun x => (relu b - x) ^ 2) hS hS' (by fun_prop)]
  have h : (fun x : ℝ => (relu b - x) ^ 2) =
      (fun x : ℝ => x ^ 2 - 2 * relu b * x + (relu b) ^ 2) := by
    funext x
    ring
  rw [h, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const]
  unfold variance
  simp only [smul_eq_mul]
  ring

private theorem rowRisk_nonneg (S a c b : ℝ) : 0 ≤ rowRisk S a c b := by
  unfold rowRisk
  exact integral_nonneg (fun _ => sq_nonneg _)

private theorem rowRisk_identity (S : ℝ) : rowRisk S 1 0 0 = 0 := by
  change (∫ p : ℝ × ℝ, (relu (1 * p.1 + 0 * p.2 + 0) - p.1) ^ 2 ∂featureLaw S) = 0
  calc
    _ = ∫ _ : ℝ × ℝ, (0 : ℝ) ∂featureLaw S := ?_
    _ = 0 := by simp
  apply integral_congr_ae
  filter_upwards [law_support S] with p hp
  have h : 0 ≤ p.1 := hp.1.1
  simp [relu, max_eq_right h]

/-- Both pure-storage competitors attain their claimed weighted variances. -/
theorem pure_objectives {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (I penalty : ℝ) :
    objective S I penalty 1 0 0 ((1 - S) / 2) = I * variance S ∧
    objective S I penalty 0 1 ((1 - S) / 2) 0 = variance S := by
  have hmean : 0 ≤ (1 - S) / 2 := by linarith
  have hdrop : rowRisk S 0 0 ((1 - S) / 2) = variance S := by
    rw [dropped_row_risk hS hS']
    simp [relu, max_eq_right hmean]
  constructor <;> simp [objective, rowRisk_identity, hdrop]

/-- Every pure model pays at least the smaller weighted variance. -/
theorem lower_bound_pure_objective {S I : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (hI : 0 ≤ I)
    (penalty w₁ w₂ b₁ b₂ : ℝ) (hpure : w₁ = 0 ∨ w₂ = 0) :
    min 1 I * variance S ≤ objective S I penalty w₁ w₂ b₁ b₂ := by
  have hv : 0 ≤ variance S := by
    unfold variance
    have hn : 0 ≤ 1 - S := sub_nonneg.mpr hS'
    positivity
  have hb : ∀ b, variance S ≤ rowRisk S 0 0 b := by
    intro b
    rw [dropped_row_risk hS hS']
    linarith [sq_nonneg (relu b - (1 - S) / 2)]
  rcases hpure with rfl | rfl
  · simp [objective]
    have hc := mul_nonneg hI (rowRisk_nonneg S (w₂ ^ 2) 0 b₂)
    have hm := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) I) hv
    linarith [hb b₁]
  · simp [objective]
    have hc := rowRisk_nonneg S (w₁ ^ 2) 0 b₁
    have hm := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) I) hv
    have hr := mul_le_mul_of_nonneg_left (hb b₂) hI
    linarith

/-- For arbitrary opposite weights, their objective is exactly an instance of
the chart in the phase diagram. The global simultaneous sign is immaterial. -/
theorem opposite_objective_has_chart {S I penalty w₁ w₂ b₁ b₂ : ℝ}
    (hcross : w₁ * w₂ < 0) :
    ∃ s > 0, ∃ t > 0, ∃ h k,
      objective S I penalty w₁ w₂ b₁ b₂ =
        objective S I penalty (Real.sqrt s) (-t * Real.sqrt s) (s * h) (s * t * k) := by
  have hw : w₁ ≠ 0 := by
    intro hz
    simp [hz] at hcross
  have hs : 0 < w₁ ^ 2 := sq_pos_of_ne_zero hw
  let t : ℝ := -(w₁ * w₂) / w₁ ^ 2
  have ht : 0 < t := div_pos (neg_pos.mpr hcross) hs
  refine ⟨w₁ ^ 2, hs, t, ht, b₁ / w₁ ^ 2, b₂ / (w₁ ^ 2 * t), ?_⟩
  have ht_sq : w₁ ^ 2 * t ^ 2 = w₂ ^ 2 := by
    dsimp [t]
    field_simp
  have ht_cross : w₁ ^ 2 * -t = w₁ * w₂ := by
    dsimp [t]
    field_simp
  have hsq := Real.sq_sqrt hs.le
  have h₁ : w₁ ^ 2 * (b₁ / w₁ ^ 2) = b₁ := by field_simp
  have h₂ : w₁ ^ 2 * t * (b₂ / (w₁ ^ 2 * t)) = b₂ := by
    field_simp [hw, ht.ne']
  unfold objective
  rw [show (Real.sqrt (w₁ ^ 2)) ^ 2 = w₁ ^ 2 from hsq,
    show (-t * Real.sqrt (w₁ ^ 2)) ^ 2 = w₂ ^ 2 by
      rw [mul_pow, hsq]
      simpa only [neg_sq, mul_comm] using ht_sq,
    show Real.sqrt (w₁ ^ 2) * (-t * Real.sqrt (w₁ ^ 2)) = w₁ * w₂ by
      calc
        _ = (Real.sqrt (w₁ ^ 2)) ^ 2 * -t := by ring
        _ = _ := by rw [hsq]; exact ht_cross,
    h₁, h₂]

/-- Multiplying the paper's moment denominators produces its two rational
quantities: the profiled gain and the penalty at which the ray can tie pure. -/
theorem rational_selector_identities (M D K t penalty : ℝ) (hK : 0 < K) (ht : 0 < t) :
    let P := 24 * t * M
    let Q := 24 * t * D
    P ^ 2 / (24 * t * (Q + 48 * penalty * t ^ 3)) =
        M ^ 2 / (D + penalty * (2 * t ^ 2)) ∧
      (P ^ 2 - 24 * K * t * Q) / (1152 * K * t ^ 4) = rayCutoff K M D (2 * t ^ 2) := by
  dsimp
  constructor
  · rw [show 24 * t * D + 48 * penalty * t ^ 3 =
        24 * t * (D + penalty * (2 * t ^ 2)) by ring]
    field_simp [ht.ne']
  · unfold rayCutoff
    field_simp [ht.ne', hK.ne']
    ring

/-- Any set of feasible candidate gains containing the pure gain and the
gain of a minimizing network has exactly the correct largest gain. -/
theorem candidate_maximum {X : Type*} (energy : X → ℝ) (C : ℝ) (x : X)
    (hx : ∀ y, energy x ≤ energy y) (candidates : Set ℝ)
    (hfeasible : ∀ z ∈ candidates, ∃ y, z = C - energy y)
    (hcomplete : C - energy x ∈ candidates) :
    IsGreatest candidates (C - energy x) := by
  refine ⟨hcomplete, ?_⟩
  intro z hz
  obtain ⟨y, rfl⟩ := hfeasible z hz
  exact sub_le_sub_left (hx y) C

/-- Once the finite comparison gives the maximal gain, equality with that gain
selects all minimizers, including ties. -/
theorem candidate_wins_iff_global {X : Type*} (energy : X → ℝ) (C : ℝ)
    {x : X} (hx : ∀ y, energy x ≤ energy y) (candidates : Set ℝ)
    (hfeasible : ∀ z ∈ candidates, ∃ y, z = C - energy y)
    (hcomplete : C - energy x ∈ candidates)
    {Z : ℝ} (hZ : IsGreatest candidates Z) (y : X) :
    C - energy y = Z ↔ ∀ z, energy y ≤ energy z := by
  have hm := candidate_maximum energy C x hx candidates hfeasible hcomplete
  have hEq : C - energy x = Z := le_antisymm (hZ.2 hm.1) (hm.2 hZ.1)
  rw [← hEq]
  constructor
  · intro h z
    have hval : energy y = energy x := by linarith
    rw [hval]
    exact hx z
  · intro hy
    linarith [hx y, hy x]

/-- If a mixed competitor ties pure at a larger penalty, it strictly beats
pure at every lower penalty. This is the strictness used at the upper boundary. -/
theorem mixed_tie_implies_strict_below (loss r B low high : ℝ) (hr : 0 < r)
    (hpenalty : low < high) (htie : loss + high * r = B) :
    loss + low * r < B := by
  have h := mul_lt_mul_of_pos_right hpenalty hr
  linarith

end
end MAIS.O51Global

#print axioms MAIS.O51Global.objective_opposite_ray
#print axioms MAIS.O51Global.targetMoment_eq
#print axioms MAIS.O51Global.pure_objectives
#print axioms MAIS.O51Global.lower_bound_pure_objective
#print axioms MAIS.O51Global.opposite_objective_has_chart
#print axioms MAIS.O51Global.ray_strictly_beats_pure_iff
#print axioms MAIS.O51Global.ray_at_cutoff_tie_iff
#print axioms MAIS.O51Global.rational_selector_identities
#print axioms MAIS.O51Global.candidate_wins_iff_global
