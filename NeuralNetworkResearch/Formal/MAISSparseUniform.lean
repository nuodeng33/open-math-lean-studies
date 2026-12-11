import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Sparse-uniform coordinate distribution

The law and single-coordinate integration facts used by the finite product
models. The sparsity restrictions appear only where normalization requires them.
-/

open MeasureTheory Set
open scoped Interval

namespace MAIS.SparseUniform

noncomputable section

/-- The sparse-uniform law, with Lebesgue mass one on the closed unit interval. -/
def coordinateLaw (s : ℝ) : Measure ℝ :=
  ENNReal.ofReal s • Measure.dirac 0 +
    ENNReal.ofReal (1 - s) • (volume.restrict (Icc 0 1))

theorem coordinateLaw_probability {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    IsProbabilityMeasure (coordinateLaw s) := by
  constructor
  simp only [coordinateLaw, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_add hs (sub_nonneg.mpr hs')]
  norm_num

theorem coordinateLaw_ae_unit (s : ℝ) :
    ∀ᵐ x ∂coordinateLaw s, x ∈ Icc 0 1 := by
  rw [ae_iff]
  change coordinateLaw s (Icc (0 : ℝ) 1)ᶜ = 0
  simp only [coordinateLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Icc.compl,
    Set.indicator_of_notMem (by simp : (0 : ℝ) ∉ (Icc (0 : ℝ) 1)ᶜ),
    mul_zero, Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty,
    add_zero]

/-- The coordinate law is finite at every real parameter. -/
theorem coordinateLaw_finite (S : ℝ) : IsFiniteMeasure (coordinateLaw S) := by
  unfold coordinateLaw
  letI : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  letI : IsFiniteMeasure (ENNReal.ofReal S • Measure.dirac (0 : ℝ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure (ENNReal.ofReal (1 - S) • volume.restrict (Icc (0 : ℝ) 1)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

theorem integral_coordinateLaw {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂coordinateLaw s) = s * f 0 + (1 - s) * (∫ x in 0..1, f x) := by
  have h0 : Integrable f (Measure.dirac 0) := integrable_dirac (by finiteness)
  have hU : Integrable f (volume.restrict (Icc 0 1)) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  rw [coordinateLaw, integral_add_measure (h0.smul_measure ENNReal.ofReal_ne_top)
    (hU.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc,
    ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal (sub_nonneg.mpr hs')]
  rfl

/-- The product law of the input coordinates. -/
def inputLaw (m : ℕ) (s : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ => coordinateLaw s

theorem inputLaw_probability (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    IsProbabilityMeasure (inputLaw m s) := by
  letI := coordinateLaw_probability hs hs'
  unfold inputLaw
  infer_instance

theorem inputLaw_ae_unit (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∀ᵐ x ∂inputLaw m s, x ∈ Icc (0 : Fin m → ℝ) 1 := by
  letI := coordinateLaw_probability hs hs'
  change ∀ᵐ x ∂inputLaw m s, (∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 1
  have h (i : Fin m) : ∀ᵐ x ∂inputLaw m s, x i ∈ Icc (0 : ℝ) 1 :=
    Measure.tendsto_eval_ae_ae (μ := fun _ => coordinateLaw s) (coordinateLaw_ae_unit s)
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact ⟨fun i => (hx i).1, fun i => (hx i).2⟩

private theorem continuous_integrable_on_support {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {K : Set α} (hK : IsCompact K) (hae : ∀ᵐ x ∂μ, x ∈ K)
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ := by
  have h := hf.continuousOn.integrableOn_compact (μ := μ) hK
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at h

theorem input_integrable {m : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) : Integrable f (inputLaw m s) := by
  letI := coordinateLaw_probability hs hs'
  letI : IsProbabilityMeasure (inputLaw m s) := by unfold inputLaw; infer_instance
  exact continuous_integrable_on_support isCompact_Icc (inputLaw_ae_unit m hs hs') hf

private theorem smul_inputLaw_le (m : ℕ) {s t : ℝ} {q : ENNReal}
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hcoord : q • coordinateLaw t ≤ coordinateLaw s) :
    q ^ m • inputLaw m t ≤ inputLaw m s := by
  letI := coordinateLaw_probability hs hs'
  letI := coordinateLaw_probability ht ht'
  induction m with
  | zero =>
    have hempty : inputLaw 0 t = inputLaw 0 s := by
      unfold inputLaw
      congr 1
      funext i
      exact Fin.elim0 i
    simp [hempty]
  | succ m ih =>
    letI : IsProbabilityMeasure (inputLaw m t) := inputLaw_probability m ht ht'
    letI : IsProbabilityMeasure (inputLaw m s) := inputLaw_probability m hs hs'
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    have hT : MeasurePreserving e ((coordinateLaw t).prod (inputLaw m t)) (inputLaw (m+1) t) :=
      (measurePreserving_piFinSuccAbove (fun _ => coordinateLaw t) 0).symm _
    have hS : MeasurePreserving e ((coordinateLaw s).prod (inputLaw m s)) (inputLaw (m+1) s) :=
      (measurePreserving_piFinSuccAbove (fun _ => coordinateLaw s) 0).symm _
    have hprod : (q • coordinateLaw t).prod (q ^ m • inputLaw m t) ≤
        (coordinateLaw s).prod (inputLaw m s) := by
      refine Measure.le_iff.mpr fun t ht => ?_
      simp only [Measure.prod_apply ht]
      exact lintegral_mono_fn' hcoord fun _ => Measure.le_iff'.mp ih _
    have hright : (coordinateLaw t).prod (q ^ m • inputLaw m t) =
        q ^ m • (coordinateLaw t).prod (inputLaw m t) := by
      calc
        _ = Measure.map Prod.swap ((q ^ m • inputLaw m t).prod (coordinateLaw t)) :=
          Measure.prod_swap.symm
        _ = _ := by rw [Measure.prod_smul_left, Measure.map_smul, Measure.prod_swap]
    calc
      q ^ (m+1) • inputLaw (m+1) t =
          Measure.map e ((q • coordinateLaw t).prod (q ^ m • inputLaw m t)) := by
        rw [Measure.prod_smul_left, hright, smul_smul, Measure.map_smul, hT.map_eq, pow_succ']
      _ ≤ Measure.map e ((coordinateLaw s).prod (inputLaw m s)) := Measure.map_mono hprod e.measurable
      _ = inputLaw (m+1) s := hS.map_eq

/-- A lower bound on both one-coordinate mixture weights transfers to every
nonnegative continuous payoff on the product input law. -/
theorem integral_ge_of_component_weights {m : ℕ} {s t c : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hc : 0 ≤ c) (hzero : c * t ≤ s) (huniform : c * (1 - t) ≤ 1 - s)
    {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    c ^ m * (∫ x, f x ∂inputLaw m t) ≤ ∫ x, f x ∂inputLaw m s := by
  have hzero' : ENNReal.ofReal c * ENNReal.ofReal t ≤ ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal hzero
  have huniform' : ENNReal.ofReal c * ENNReal.ofReal (1 - t) ≤ ENNReal.ofReal (1 - s) := by
    rw [← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal huniform
  have hcoord : ENNReal.ofReal c • coordinateLaw t ≤ coordinateLaw s := by
    refine Measure.le_iff'.mpr fun A => ?_
    simp only [coordinateLaw, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    exact add_le_add (mul_le_mul_right' hzero' _) (mul_le_mul_right' huniform' _)
  have h := integral_mono_measure (smul_inputLaw_le m hs hs' ht ht' hcoord)
    (Filter.Eventually.of_forall hn) (input_integrable hs hs' hf)
  rwa [integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc, smul_eq_mul] at h

/-- An upper bound on the sum of the two equal-activity conditional losses
controls the interpolation error for the two-coordinate risk polynomial. -/
theorem two_coordinate_chord_le (loss₀ loss₁ loss₂ M l r t : ℝ)
    (hMiddle : 0 ≤ loss₁) (hOuter : loss₀ + loss₂ ≤ M)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let f := fun q : ℝ => (1 - q) ^ 2 * loss₀ + q * (1 - q) * loss₁ + q ^ 2 * loss₂
    (1 - t) * f l + t * f r ≤ f ((1 - t) * l + t * r) + t * (1 - t) * (r - l) ^ 2 * M := by
  dsimp
  have hweight : 0 ≤ t * (1 - t) * (r - l) ^ 2 :=
    mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg _)
  have h := mul_le_mul_of_nonneg_left (show loss₀ + loss₂ - loss₁ ≤ M by linarith) hweight
  nlinarith only [h]

/-- The all-uniform component remains in the input law with mass `(1 - s)^m`. -/
theorem all_active_inputLaw_le (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (ENNReal.ofReal (1 - s)) ^ m • inputLaw m 0 ≤ inputLaw m s := by
  refine smul_inputLaw_le m hs hs' le_rfl zero_le_one ?_
  have hdense : coordinateLaw 0 = volume.restrict (Icc (0 : ℝ) 1) := by simp [coordinateLaw]
  rw [hdense, coordinateLaw]
  refine Measure.le_iff'.mpr fun A => ?_
  rw [Measure.add_apply]
  exact le_add_left le_rfl

/-- Dense comparisons transfer by keeping only the all-active input component. -/
theorem all_active_integral_le {m : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    (1 - s) ^ m * (∫ x, f x ∂inputLaw m 0) ≤ ∫ x, f x ∂inputLaw m s := by
  have h := integral_mono_measure (all_active_inputLaw_le m hs hs')
    (Filter.Eventually.of_forall hn) (input_integrable hs hs' hf)
  rw [integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr hs'),
    smul_eq_mul] at h
  exact h

/-- A uniform bound on the input cube controls the loss on the other supports. -/
theorem integral_le_all_active_add_bound {m : ℕ} {s C : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {f : (Fin m → ℝ) → ℝ} (hf : Continuous f)
    (hC : ∀ x ∈ Icc (0 : Fin m → ℝ) 1, f x ≤ C) :
    (∫ x, f x ∂inputLaw m s) ≤
      (1 - s) ^ m * (∫ x, f x ∂inputLaw m 0) + (1 - (1 - s) ^ m) * C := by
  let g := fun x => max (C - f x) 0
  have hg : Continuous g := (continuous_const.sub hf).max continuous_const
  have hg_nonneg (x) : 0 ≤ g x := le_max_right _ _
  have complement {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
      (∫ x, g x ∂inputLaw m t) = C - ∫ x, f x ∂inputLaw m t := by
    letI : IsProbabilityMeasure (inputLaw m t) := inputLaw_probability m ht ht'
    have heq : g =ᵐ[inputLaw m t] fun x => C - f x :=
      (inputLaw_ae_unit m ht ht').mono fun x hx => max_eq_left (sub_nonneg.mpr (hC x hx))
    rw [integral_congr_ae heq, integral_sub (integrable_const C) (input_integrable ht ht' hf)]
    simp
  have h := all_active_integral_le hs hs' hg hg_nonneg
  rw [complement le_rfl zero_le_one, complement hs hs'] at h
  nlinarith only [h]

theorem marginal_integral {m : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (i : Fin m) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f (x i) ∂inputLaw m s) = ∫ x, f x ∂coordinateLaw s := by
  letI := coordinateLaw_probability hs hs'
  have hp := measurePreserving_eval (fun _ : Fin m => coordinateLaw s) i
  rw [← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable).symm


/-- Split the finite product into one coordinate and the remaining coordinates. -/
theorem integral_split_coord {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (i : Fin (n + 1)) {f : (Fin (n + 1) → ℝ) → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂inputLaw (n + 1) s) =
      ∫ y, ∫ t, f (Fin.insertNth i t y) ∂coordinateLaw s ∂inputLaw n s := by
  letI := coordinateLaw_probability hs hs'
  letI : IsProbabilityMeasure (inputLaw n s) := by unfold inputLaw; infer_instance
  let eqv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hp : MeasurePreserving eqv ((coordinateLaw s).prod (inputLaw n s))
      (inputLaw (n + 1) s) :=
    (measurePreserving_piFinSuccAbove (fun _ => coordinateLaw s) i).symm _
  have hint : Integrable (fun z => f (eqv z)) ((coordinateLaw s).prod (inputLaw n s)) :=
    (hp.integrable_comp_emb eqv.measurableEmbedding).2 (input_integrable hs hs' hf)
  exact (hp.integral_comp' f).symm.trans (integral_prod_symm _ hint)

/-- Continuous real functions are integrable against the compactly supported coordinate law. -/
theorem coordinate_integrable (s : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (coordinateLaw s) := by
  letI := coordinateLaw_finite s
  exact continuous_integrable_on_support isCompact_Icc (coordinateLaw_ae_unit s) hf

/-- Continuous functions of two coordinates are integrable against the product law. -/
theorem pair_integrable (s : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f ((coordinateLaw s).prod (coordinateLaw s)) := by
  letI := coordinateLaw_finite s
  have h : ∀ᵐ p ∂(coordinateLaw s).prod (coordinateLaw s), p ∈ (Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1) := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
    filter_upwards [coordinateLaw_ae_unit s] with x hx
    filter_upwards [coordinateLaw_ae_unit s] with y hy
    exact ⟨hx, hy⟩
  exact continuous_integrable_on_support (isCompact_Icc.prod isCompact_Icc) h hf


/-- With a common nonnegative threshold, clipping the total of nonnegative
inputs retains at least the sum of their individual clipped contributions. -/
theorem sum_clipped_le_clipped_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, max 0 (x i - t) ≤ max 0 ((∑ i ∈ s, x i) - t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hxi := hx i (Finset.mem_insert_self i s)
    have hxs : ∀ j ∈ s, 0 ≤ x j := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have hsum0 : 0 ≤ ∑ j ∈ s, x j := Finset.sum_nonneg hxs
    refine (add_le_add_left (ih hxs) _).trans ?_
    by_cases hleft : x i ≤ t
    · rw [max_eq_left (sub_nonpos.mpr hleft), zero_add]
      exact max_le_max le_rfl (by linarith)
    by_cases hright : (∑ j ∈ s, x j) ≤ t
    · rw [max_eq_left (sub_nonpos.mpr hright), add_zero]
      exact max_le_max le_rfl (by linarith)
    rw [max_eq_right (by linarith : 0 ≤ x i - t),
      max_eq_right (by linarith : 0 ≤ (∑ j ∈ s, x j) - t)]
    exact le_trans (by linarith) (le_max_right _ _)

end

end MAIS.SparseUniform
