module

public import MAISAlignmentFrontier
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# O51: unequal feature importances exclude a balanced opposite pair

The objective uses the independent physical sparse-uniform law and two free biases.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace MAIS.PhaseSymmetry

noncomputable section

open AlignmentFrontier (coordinateLaw)

/-- Independent sparse-uniform inputs for the two coordinates. -/
def featureLaw (S : ℝ) : Measure (ℝ × ℝ) :=
  (coordinateLaw S).prod (coordinateLaw S)

instance coordinateLawFinite (S : ℝ) : IsFiniteMeasure (coordinateLaw S) := by
  unfold coordinateLaw
  let : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  let : IsFiniteMeasure (ENNReal.ofReal S • Measure.dirac (0 : ℝ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (ENNReal.ofReal (1 - S) • volume.restrict (Icc (0 : ℝ) 1)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

/-- The input law is a probability measure at every physical sparsity. -/
theorem featureLaw_probability {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    IsProbabilityMeasure (featureLaw S) := by
  let : IsProbabilityMeasure (coordinateLaw S) := by
    constructor
    simp only [coordinateLaw, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
    rw [← ENNReal.ofReal_add hS (sub_nonneg.mpr hS')]
    norm_num
  unfold featureLaw
  infer_instance

private theorem coordinate_ae_unit (S : ℝ) : ∀ᵐ x ∂coordinateLaw S, x ∈ Icc 0 1 := by
  rw [coordinateLaw, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by simp) _,
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _⟩

private theorem feature_ae_unit (S : ℝ) :
    ∀ᵐ p ∂featureLaw S, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
  filter_upwards [coordinate_ae_unit S] with x hx
  filter_upwards [coordinate_ae_unit S] with y hy
  exact ⟨hx, hy⟩

private theorem continuous_integrable {S : ℝ} {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f (featureLaw S) := by
  let : IsFiniteMeasure (featureLaw S) := by unfold featureLaw; infer_instance
  have h := hf.continuousOn.integrableOn_compact (μ := featureLaw S)
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (feature_ae_unit S)] at h

def preactivation (a c b : ℝ) (p : ℝ × ℝ) : ℝ := a * p.1 + c * p.2 + b

def output (a c b : ℝ) (p : ℝ × ℝ) : ℝ := relu (preactivation a c b p)

def rowError (a c b : ℝ) (p : ℝ × ℝ) : ℝ := output a c b p - p.1

/-- The unweighted risk of a row, with its target coordinate written first. -/
def rowRisk (S a c b : ℝ) : ℝ := ∫ p, rowError a c b p ^ 2 ∂featureLaw S

/-- Tied one-hidden-unit risk with two freely varying biases and off-diagonal penalty.
The second risk writes the coordinates in reverse order, using exchange of the identical laws. -/
def objective (S I penalty w₁ w₂ b₁ b₂ : ℝ) : ℝ :=
  rowRisk S (w₁ ^ 2) (w₁ * w₂) b₁ + I * rowRisk S (w₂ ^ 2) (w₁ * w₂) b₂ +
    2 * penalty * (w₁ * w₂) ^ 2

/-- The reordering in the second row has exactly its physical integrated loss. -/
theorem rowRisk_exchange (S a c b : ℝ) :
    (∫ p : ℝ × ℝ, (relu (c * p.1 + a * p.2 + b) - p.2) ^ 2 ∂featureLaw S) =
      rowRisk S a c b := by
  unfold rowRisk rowError output preactivation featureLaw
  rw [← integral_prod_swap (fun p : ℝ × ℝ => (relu (a * p.1 + c * p.2 + b) - p.1) ^ 2)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    simp only [Prod.fst_swap, Prod.snd_swap, add_comm (c * p.1) (a * p.2)]

/-- The objective integrates the two physical coordinate reconstruction errors and adds
the squared off-diagonal penalty of the tied rank-one Gram matrix. -/
theorem objective_eq_joint_integral (S I penalty w₁ w₂ b₁ b₂ : ℝ) :
    objective S I penalty w₁ w₂ b₁ b₂ =
      (∫ p : ℝ × ℝ,
        (relu (w₁ ^ 2 * p.1 + (w₁ * w₂) * p.2 + b₁) - p.1) ^ 2 +
        I * (relu ((w₁ * w₂) * p.1 + w₂ ^ 2 * p.2 + b₂) - p.2) ^ 2 ∂featureLaw S) +
      2 * penalty * (w₁ * w₂) ^ 2 := by
  have h₁ : Integrable
      (fun p : ℝ × ℝ => (relu (w₁ ^ 2 * p.1 + (w₁ * w₂) * p.2 + b₁) - p.1) ^ 2)
      (featureLaw S) := continuous_integrable (by unfold relu; fun_prop)
  have h₂ : Integrable
      (fun p : ℝ × ℝ => (relu ((w₁ * w₂) * p.1 + w₂ ^ 2 * p.2 + b₂) - p.2) ^ 2)
      (featureLaw S) := continuous_integrable (by unfold relu; fun_prop)
  rw [integral_add h₁ (h₂.const_mul I), integral_const_mul, rowRisk_exchange]
  rfl

private def ownSlopeIntegrand (a c b : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < preactivation a c b p then 2 * rowError a c b p * p.1 else 0

private theorem ae_ownSlope_switch {a : ℝ} (ha : a ≠ 0) (S c b : ℝ) :
    ∀ᵐ p ∂featureLaw S, p.1 = 0 ∨ preactivation a c b p ≠ 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 = 0 ∨ preactivation a c b p ≠ 0} := by
    change MeasurableSet ({p : ℝ × ℝ | p.1 = 0} ∪ {p : ℝ × ℝ | preactivation a c b p ≠ 0})
    apply MeasurableSet.union
    · exact measurableSet_eq_fun measurable_fst measurable_const
    · exact (measurableSet_eq_fun (by unfold preactivation; fun_prop) measurable_const).compl
  rw [featureLaw, Measure.ae_prod_iff_ae_ae hm, Measure.ae_ae_comm hm]
  apply Filter.Eventually.of_forall
  intro y
  rw [coordinateLaw, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure (by simp) _, Measure.ae_smul_measure ?_ _⟩
  apply ae_restrict_of_ae
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ -(c * y + b) / a := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with x hx
  right
  intro he
  apply hx
  apply (eq_div_iff ha).2
  unfold preactivation at he
  dsimp at he
  linarith

private theorem hasDerivAt_ownSlope_point {a c b : ℝ} {p : ℝ × ℝ}
    (h : p.1 = 0 ∨ preactivation a c b p ≠ 0) :
    HasDerivAt (fun t => rowError t c b p ^ 2) (ownSlopeIntegrand a c b p) a := by
  rcases h with hx | hn
  · simpa [rowError, output, preactivation, ownSlopeIntegrand, hx] using
      hasDerivAt_const a ((relu (c * p.2 + b)) ^ 2)
  have hpre : HasDerivAt (fun t => preactivation t c b p) p.1 a := by
    unfold preactivation
    simpa using (((hasDerivAt_id a).mul_const p.1).add_const (c * p.2)).add_const b
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hev : ∀ᶠ t in 𝓝 a, preactivation t c b p < 0 :=
      hpre.continuousAt.eventually_lt continuousAt_const hneg
    have heq : (fun _ : ℝ => (0 - p.1) ^ 2) =ᶠ[𝓝 a] fun t => rowError t c b p ^ 2 := by
      filter_upwards [hev] with t ht
      simp [rowError, output, relu, max_eq_left ht.le]
    simpa [ownSlopeIntegrand, not_lt_of_ge hneg.le] using
      (hasDerivAt_const a ((0 - p.1) ^ 2)).congr_of_eventuallyEq heq.symm
  · have hev : ∀ᶠ t in 𝓝 a, 0 < preactivation t c b p :=
      continuousAt_const.eventually_lt hpre.continuousAt hpos
    have heq : (fun t => (preactivation t c b p - p.1) ^ 2) =ᶠ[𝓝 a]
        fun t => rowError t c b p ^ 2 := by
      filter_upwards [hev] with t ht
      simp [rowError, output, relu, max_eq_right ht.le]
    simpa [ownSlopeIntegrand, hpos, rowError, output, relu, max_eq_right hpos.le, mul_assoc] using
      ((hpre.sub_const p.1).pow 2).congr_of_eventuallyEq heq.symm

private theorem lipschitz_row_sq {a c b : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    LipschitzOnWith (Real.nnabs (2 * (|a| + |c| + |b| + 2)))
      (fun t => rowError t c b p ^ 2) (Metric.ball a 1) := by
  have hx : |p.1| ≤ 1 := (abs_of_nonneg hp.1.1).trans_le hp.1.2
  have hy : |p.2| ≤ 1 := (abs_of_nonneg hp.2.1).trans_le hp.2.2
  have herr (t : ℝ) (ht : t ∈ Metric.ball a 1) :
      |rowError t c b p| ≤ |a| + |c| + |b| + 2 := by
    have hta : |t| ≤ |a| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have h := abs_sub_le t a 0
      simp only [sub_zero] at h
      linarith
    have hpre : |preactivation t c b p| ≤ |a| + |c| + |b| + 1 := by
      have htprod : |t| * |p.1| ≤ |t| := mul_le_of_le_one_right (abs_nonneg _) hx
      have hcprod : |c| * |p.2| ≤ |c| := mul_le_of_le_one_right (abs_nonneg _) hy
      unfold preactivation
      calc
        _ ≤ |t * p.1 + c * p.2| + |b| := abs_add_le _ _
        _ ≤ |t| * |p.1| + |c| * |p.2| + |b| := by
          rw [← abs_mul, ← abs_mul]
          gcongr
          exact abs_add_le _ _
        _ ≤ _ := by linarith
    have hout : |output t c b p| ≤ |preactivation t c b p| := by
      unfold output relu
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (le_abs_self _)
    unfold rowError
    calc
      _ ≤ |output t c b p| + |p.1| := abs_sub _ _
      _ ≤ _ := by linarith
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht u hu
  have hd : |rowError t c b p - rowError u c b p| ≤ |t - u| := by
    unfold rowError output relu
    rw [sub_sub_sub_cancel_right]
    calc
      _ ≤ |preactivation t c b p - preactivation u c b p| := by
        simpa only [max_comm _ (0 : ℝ)] using
          abs_max_sub_max_le_abs (preactivation t c b p) (preactivation u c b p) 0
      _ = |t - u| * |p.1| := by rw [← abs_mul]; congr 1; unfold preactivation; ring
      _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) hx
  have hs : |rowError t c b p + rowError u c b p| ≤ 2 * (|a| + |c| + |b| + 2) := by
    have h := abs_add_le (rowError t c b p) (rowError u c b p)
    linarith [herr t ht, herr u hu]
  rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs,
    abs_of_nonneg (by positivity : 0 ≤ 2 * (|a| + |c| + |b| + 2))]
  calc
    _ = |rowError t c b p + rowError u c b p| * |rowError t c b p - rowError u c b p| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ _ := mul_le_mul hs hd (abs_nonneg _) (by positivity)

private theorem hasDerivAt_rowRisk {S a c b : ℝ} (ha : a ≠ 0) :
    Integrable (ownSlopeIntegrand a c b) (featureLaw S) ∧
      HasDerivAt (fun t => rowRisk S t c b)
        (∫ p, ownSlopeIntegrand a c b p ∂featureLaw S) a := by
  let : IsFiniteMeasure (featureLaw S) := by unfold featureLaw; infer_instance
  refine hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun t p => rowError t c b p ^ 2)
    (F' := ownSlopeIntegrand a c b) (bound := fun _ => 2 * (|a| + |c| + |b| + 2))
    (Metric.ball_mem_nhds a (show (0 : ℝ) < 1 by norm_num)) ?_ ?_ ?_ ?_ (integrable_const _) ?_
  · apply Filter.Eventually.of_forall
    intro t
    exact (show Continuous (fun p => rowError t c b p ^ 2) by
      unfold rowError output preactivation relu; fun_prop).aestronglyMeasurable
  · exact continuous_integrable (by unfold rowError output preactivation relu; fun_prop)
  · apply Measurable.aestronglyMeasurable
    unfold ownSlopeIntegrand
    apply Measurable.ite
    · exact measurableSet_lt measurable_const (by unfold preactivation; fun_prop)
    · unfold rowError output preactivation relu; fun_prop
    · exact measurable_const
  · filter_upwards [feature_ae_unit S] with p hp
    exact lipschitz_row_sq hp
  · filter_upwards [ae_ownSlope_switch ha S c b] with p hp
    exact hasDerivAt_ownSlope_point hp

/-- The global inequality allows all real tied weights and both biases. -/
def GloballyMinimizes (S I penalty w₁ w₂ b₁ b₂ : ℝ) : Prop :=
  ∀ v₁ v₂ d₁ d₂ : ℝ,
    objective S I penalty w₁ w₂ b₁ b₂ ≤ objective S I penalty v₁ v₂ d₁ d₂

/-- A balanced minimizer can use a shared bias because the exchanged row risks coincide. -/
theorem shared_bias_minimizes {S I penalty w b₁ b₂ : ℝ} (hI : 0 < I)
    (h : GloballyMinimizes S I penalty w (-w) b₁ b₂) :
    GloballyMinimizes S I penalty w (-w) b₁ b₁ := by
  have hb := h w (-w) b₂ b₂
  unfold objective at hb
  have hr : rowRisk S (w ^ 2) (w * -w) b₁ ≤ rowRisk S (w ^ 2) (w * -w) b₂ := by
    linarith
  have hr' : rowRisk S ((-w) ^ 2) (w * -w) b₁ ≤ rowRisk S ((-w) ^ 2) (w * -w) b₂ := by
    simpa only [neg_sq] using hr
  intro v₁ v₂ d₁ d₂
  apply le_trans _ (h v₁ v₂ d₁ d₂)
  unfold objective
  gcongr

private theorem tilt_stationary {S I penalty w b : ℝ} (hw : w ≠ 0) (hne : I ≠ 1)
    (h : GloballyMinimizes S I penalty w (-w) b b) :
    (∫ p, ownSlopeIntegrand (w ^ 2) (-(w ^ 2)) b p ∂featureLaw S) = 0 := by
  let a := w ^ 2
  let D := ∫ p, ownSlopeIntegrand a (-a) b p ∂featureLaw S
  have ha : a ≠ 0 := pow_ne_zero _ hw
  have hrow := (hasDerivAt_rowRisk (S := S) (c := -a) (b := b) ha).2
  have hplus : HasDerivAt (fun t => a * (Real.exp t) ^ 2) (2 * a) 0 := by
    convert ((Real.hasDerivAt_exp 0).pow 2).const_mul a using 1
    simp
    ring
  have hminus : HasDerivAt (fun t => a * (Real.exp (-t)) ^ 2) (-2 * a) 0 := by
    have hneg := (hasDerivAt_id (0 : ℝ)).neg
    have hexp := (Real.hasDerivAt_exp (- (0 : ℝ))).comp 0 hneg
    convert (hexp.pow 2).const_mul a using 1
    · rfl
    · norm_num [Function.comp_apply]
      ring
  have hplus' : HasDerivAt (fun t => rowRisk S (a * (Real.exp t) ^ 2) (-a) b) (D * (2 * a)) 0 := by
    have hrow' : HasDerivAt (fun t => rowRisk S t (-a) b) D (a * (Real.exp 0) ^ 2) := by
      simpa using hrow
    have H := hrow'.comp 0 hplus
    change HasDerivAt (fun t => rowRisk S (a * (Real.exp t)^2) (-a) b) (D * (2*a)) 0 at H
    exact H
  have hminus' : HasDerivAt (fun t => rowRisk S (a * (Real.exp (-t)) ^ 2) (-a) b)
      (D * (-2 * a)) 0 := by
    have hrow' : HasDerivAt (fun t => rowRisk S t (-a) b) D (a * (Real.exp (-0)) ^ 2) := by
      simpa using hrow
    have H := HasDerivAt.comp (h₂ := fun t => rowRisk S t (-a) b) (h := fun t => a * (Real.exp (-t))^2) 0 hrow' hminus
    change HasDerivAt (fun t => rowRisk S (a * (Real.exp (-t))^2) (-a) b) (D * (-2*a)) 0 at H
    exact H
  let F := fun t : ℝ => rowRisk S (a * (Real.exp t) ^ 2) (-a) b +
    I * rowRisk S (a * (Real.exp (-t)) ^ 2) (-a) b + 2 * penalty * (-a) ^ 2
  have hder : HasDerivAt F ((1 - I) * (2 * a) * D) 0 := by
    unfold F
    convert (hplus'.add (hminus'.const_mul I)).add_const (2 * penalty * (-a) ^ 2) using 1
    ring
  have hF (t : ℝ) : F t = objective S I penalty (w * Real.exp t) (-w * Real.exp (-t)) b b := by
    have hcross : (w * Real.exp t) * (-w * Real.exp (-t)) = -a := by
      calc
        _ = -(w ^ 2) * (Real.exp t * Real.exp (-t)) := by ring
        _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [objective, hcross]
    simp only [F, a, mul_pow, neg_sq]
  have hmin : IsLocalMin F 0 := Filter.Eventually.of_forall fun t => by
    rw [hF, hF]
    simpa using h (w * Real.exp t) (-w * Real.exp (-t)) b b
  have hz := hmin.hasDerivAt_eq_zero hder
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (sub_ne_zero.mpr hne.symm)
    (mul_ne_zero (by norm_num) ha))

private theorem output_scale (a c b t : ℝ) (p : ℝ × ℝ) :
    output (t ^ 2 * a) (t ^ 2 * c) (t ^ 2 * b) p = t ^ 2 * output a c b p := by
  have h : preactivation (t ^ 2 * a) (t ^ 2 * c) (t ^ 2 * b) p =
      t ^ 2 * preactivation a c b p := by unfold preactivation; ring
  unfold output relu
  rw [h]
  simpa only [mul_zero] using (mul_max_of_nonneg (0 : ℝ) (preactivation a c b p) (sq_nonneg t)).symm

private theorem radial_moment_nonneg {S a c b : ℝ}
    (hD : Integrable (ownSlopeIntegrand a c b) (featureLaw S))
    (hz : (∫ p, ownSlopeIntegrand a c b p ∂featureLaw S) = 0) :
    0 ≤ ∫ p, rowError a c b p * output a c b p ∂featureLaw S := by
  have hprod : Integrable (fun p => rowError a c b p * output a c b p) (featureLaw S) :=
    continuous_integrable (by unfold rowError output preactivation relu; fun_prop)
  have hsub : 0 ≤ ∫ p, rowError a c b p * output a c b p -
      (2 : ℝ)⁻¹ * ownSlopeIntegrand a c b p ∂featureLaw S := by
    apply integral_nonneg
    intro p
    change 0 ≤ rowError a c b p * output a c b p - (2 : ℝ)⁻¹ * ownSlopeIntegrand a c b p
    by_cases hp : 0 < preactivation a c b p
    · simp only [ownSlopeIntegrand, ite_eq_left hp]
      calc
        0 ≤ rowError a c b p ^ 2 := sq_nonneg _
        _ = _ := by unfold rowError; ring
    · have hout : output a c b p = 0 := max_eq_left (le_of_not_gt hp)
      simp only [ownSlopeIntegrand, ite_eq_right hp, hout, mul_zero, sub_zero, le_refl]
  rw [integral_sub hprod (hD.const_mul _), integral_const_mul, hz, mul_zero, sub_zero] at hsub
  exact hsub

private theorem hasDerivAt_radialRow (S a c b : ℝ) :
    HasDerivAt (fun t => rowRisk S (t ^ 2 * a) (t ^ 2 * c) (t ^ 2 * b))
      (4 * ∫ p, rowError a c b p * output a c b p ∂featureLaw S) 1 := by
  let M := ∫ p, rowError a c b p * output a c b p ∂featureLaw S
  let Q := ∫ p, output a c b p ^ 2 ∂featureLaw S
  have hpoly (t : ℝ) :
      rowRisk S (t ^ 2 * a) (t ^ 2 * c) (t ^ 2 * b) =
        rowRisk S a c b + (2 * (t ^ 2 - 1)) * M + (t ^ 2 - 1) ^ 2 * Q := by
    have h1 : Integrable (fun p => rowError a c b p ^ 2) (featureLaw S) :=
      continuous_integrable (by unfold rowError output preactivation relu; fun_prop)
    have h2 : Integrable (fun p => rowError a c b p * output a c b p) (featureLaw S) :=
      continuous_integrable (by unfold rowError output preactivation relu; fun_prop)
    have h3 : Integrable (fun p => output a c b p ^ 2) (featureLaw S) :=
      continuous_integrable (by unfold output preactivation relu; fun_prop)
    have hsq : (fun p => rowError (t ^ 2 * a) (t ^ 2 * c) (t ^ 2 * b) p ^ 2) =
        (fun p =>
          rowError a c b p ^ 2 + (2 * (t ^ 2 - 1)) * (rowError a c b p * output a c b p) +
            (t ^ 2 - 1) ^ 2 * output a c b p ^ 2) := by
      funext p
      unfold rowError
      rw [output_scale]
      ring
    unfold rowRisk M Q
    have h2' := h2.const_mul (2 * (t ^ 2 - 1))
    have h3' := h3.const_mul ((t ^ 2 - 1) ^ 2)
    have h12 : Integrable (fun p => rowError a c b p ^ 2 +
        (2 * (t ^ 2 - 1)) * (rowError a c b p * output a c b p)) (featureLaw S) := h1.add h2'
    rw [hsq, integral_add h12 h3', integral_add h1 h2', integral_const_mul, integral_const_mul]
  simp_rw [hpoly]
  have hshift := ((hasDerivAt_id (1 : ℝ)).pow 2).sub_const 1
  have hp := ((hshift.const_mul 2).mul_const M).const_add (rowRisk S a c b)
  convert hp.add ((hshift.pow 2).mul_const Q) using 1
  · funext t; simp [Pi.add_apply, Pi.pow_apply, id_eq]
  · norm_num [Pi.pow_apply, id_eq, M]

/-- For positive importance and penalty, unequal importance rules out every nonzero balanced
opposite pair of tied weights, even when both biases are optimized freely. -/
theorem nonzero_balanced_opposite_not_global {S I penalty w b₁ b₂ : ℝ}
    (hI : 0 < I) (hne : I ≠ 1) (hp : 0 < penalty) (hw : w ≠ 0) :
    ¬GloballyMinimizes S I penalty w (-w) b₁ b₂ := by
  intro h
  have hshared := shared_bias_minimizes hI h
  let a := w ^ 2
  have ha : 0 < a := sq_pos_of_ne_zero hw
  have hz := tilt_stationary hw hne hshared
  have hD := (hasDerivAt_rowRisk (S := S) (c := -a) (b := b₁) ha.ne').1
  let M := ∫ p, rowError a (-a) b₁ p * output a (-a) b₁ p ∂featureLaw S
  have hm : 0 ≤ M := radial_moment_nonneg hD hz
  let F := fun t : ℝ => objective S I penalty (t * w) (t * -w) (t ^ 2 * b₁) (t ^ 2 * b₁)
  have hmin : IsLocalMin F 1 := Filter.Eventually.of_forall fun t => by
    simpa [F] using hshared (t * w) (t * -w) (t ^ 2 * b₁) (t ^ 2 * b₁)
  have hcross (t : ℝ) : (t * w) * (t * -w) = t ^ 2 * -a := by dsimp [a]; ring
  have hF (t : ℝ) :
      F t = rowRisk S (t ^ 2 * a) (t ^ 2 * -a) (t ^ 2 * b₁) +
        I * rowRisk S (t ^ 2 * a) (t ^ 2 * -a) (t ^ 2 * b₁) +
          (2 * penalty * a ^ 2) * t ^ 4 := by
    simp only [F, objective, hcross, mul_pow, neg_sq, a]
    ring
  have hr := hasDerivAt_radialRow S a (-a) b₁
  have hpen := ((hasDerivAt_id (1 : ℝ)).pow 4).const_mul (2 * penalty * a ^ 2)
  have hf : HasDerivAt F (4 * M + I * (4 * M) + 8 * penalty * a ^ 2) 1 := by
    rw [funext hF]
    convert (hr.add (hr.const_mul I)).add hpen using 1
    · funext t; simp [Pi.add_apply, Pi.pow_apply, id_eq]
    · norm_num [Pi.pow_apply, id_eq, M] ; ring
  have hstat := hmin.hasDerivAt_eq_zero hf
  have hstrict : 0 < 4 * M + I * (4 * M) + 8 * penalty * a ^ 2 := by positivity
  exact hstrict.ne' hstat

#print axioms featureLaw_probability
#print axioms rowRisk_exchange
#print axioms objective_eq_joint_integral
#print axioms shared_bias_minimizes
#print axioms nonzero_balanced_opposite_not_global

end

end MAIS.PhaseSymmetry
