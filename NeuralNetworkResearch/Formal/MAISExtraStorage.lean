import MAISAlignmentFrontier

/-!
# MAIS O49: three stored columns on one hidden axis

The network is tied with a linear hidden axis and rectified outputs. All risks
are integrated against the sparse-uniform product law from the O48 companion.
-/

open MeasureTheory Set
open scoped BigOperators Interval

namespace MAIS.ExtraStorage

open AlignmentFrontier (coordinateLaw inputLaw)

noncomputable section

private theorem coordinateLaw_probability {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    IsProbabilityMeasure (coordinateLaw s) := by
  constructor
  simp only [coordinateLaw, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_add hs (sub_nonneg.mpr hs')]
  norm_num

private theorem coordinateLaw_ae_unit (s : ℝ) :
    ∀ᵐ x ∂coordinateLaw s, x ∈ Icc 0 1 := by
  rw [ae_iff]
  change coordinateLaw s (Icc (0 : ℝ) 1)ᶜ = 0
  simp only [coordinateLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Icc.compl,
    Set.indicator_of_notMem (by simp : (0 : ℝ) ∉ (Icc (0 : ℝ) 1)ᶜ),
    mul_zero, Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty,
    add_zero]

private theorem inputLaw_ae_unit (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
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

private theorem input_integrable {m : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) : Integrable f (inputLaw m s) := by
  letI := coordinateLaw_probability hs hs'
  letI : IsProbabilityMeasure (inputLaw m s) := by unfold inputLaw; infer_instance
  exact continuous_integrable_on_support isCompact_Icc (inputLaw_ae_unit m hs hs') hf

private theorem integral_coordinateLaw {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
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

private theorem marginal_integral {m : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (i : Fin m) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f (x i) ∂inputLaw m s) = ∫ x, f x ∂coordinateLaw s := by
  letI := coordinateLaw_probability hs hs'
  have hp := measurePreserving_eval (fun _ : Fin m => coordinateLaw s) i
  rw [← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable).symm

/-- Split the finite product into one coordinate and the remaining coordinates. -/
private theorem integral_split_coord {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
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

private theorem integral_pair_mixture {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ x, ∫ y, f x y ∂coordinateLaw s ∂coordinateLaw s) = pairExpectation s f := by

  have hfirst : Continuous (fun x => f x 0) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have hsecond : Continuous (fun y => f 0 y) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hinner : Continuous (fun x => ∫ y in 0..1, f x y) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous (μ := volume) hf isCompact_Icc
  have heval (x : ℝ) :
      (∫ y, f x y ∂coordinateLaw s) =
        s * f x 0 + (1 - s) * (∫ y in 0..1, f x y) :=
    integral_coordinateLaw hs hs' (hf.comp (continuous_const.prodMk continuous_id))
  simp_rw [heval]
  rw [integral_coordinateLaw hs hs' ((continuous_const.mul hfirst).add (continuous_const.mul hinner)),
    intervalIntegral.integral_add ((continuous_const.mul hfirst).intervalIntegrable 0 1)
      ((continuous_const.mul hinner).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, pairExpectation]
  ring

/-- A tied, one-axis dictionary with freely chosen output biases. -/
def prediction (w b x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  MAIS.relu (w i * (∑ j, w j * x j) + b i)

def loss (w b x : Fin 3 → ℝ) : ℝ :=
  ∑ i, (x i - prediction w b x i) ^ 2

/-- The O49 population risk, with activation probability q. -/
def risk (q : ℝ) (w b : Fin 3 → ℝ) : ℝ :=
  ∫ x, loss w b x ∂inputLaw 3 (1 - q)

def trialWeight : Fin 3 → ℝ := ![12 / 13, 5 / 13, -1]

def trialBias : Fin 3 → ℝ := ![-35 / 676, 0, 0]

def gamma : ℝ := (35 / 169) ^ 2 / 8

private theorem continuous_loss (w b : Fin 3 → ℝ) : Continuous (loss w b) := by
  unfold loss prediction MAIS.relu
  fun_prop

private theorem continuous_cons {n : ℕ} :
    Continuous (fun p : ℝ × (Fin n → ℝ) => @Fin.cons n (fun _ => ℝ) p.1 p.2) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using continuous_fst
  · simpa only [Fin.cons_succ] using (continuous_apply j).comp continuous_snd

private theorem continuous_coord_integral {A : Type*} [TopologicalSpace A] [T2Space A]
    [FirstCountableTopology A] [LocallyCompactSpace A]
    {f : A × ℝ → ℝ} (hf : Continuous f) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Continuous (fun x => ∫ t, f (x, t) ∂coordinateLaw s) := by
  have heval (x : A) := integral_coordinateLaw hs hs'
    (f := fun t => f (x, t)) (hf.comp (continuous_const.prodMk continuous_id))
  simp_rw [heval]
  apply Continuous.add
  · exact continuous_const.mul (hf.comp (continuous_id.prodMk continuous_const))
  · apply continuous_const.mul
    simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun x t => f (x, t)) hf isCompact_Icc

private theorem integral_coords_three {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂inputLaw 3 s) =
      ∫ z, ∫ y, ∫ t, f (![t, y, z]) ∂coordinateLaw s ∂coordinateLaw s ∂coordinateLaw s := by
  have h2 : Continuous (fun y : Fin 2 → ℝ => ∫ t, f (Fin.cons t y) ∂coordinateLaw s) :=
    continuous_coord_integral (hf.comp (continuous_cons.comp continuous_swap)) hs hs'
  have h1 : Continuous (fun z : Fin 1 → ℝ =>
      ∫ y, (∫ t, f (Fin.cons t (Fin.cons y z)) ∂coordinateLaw s) ∂coordinateLaw s) :=
    continuous_coord_integral (h2.comp (continuous_cons.comp continuous_swap)) hs hs'
  rw [integral_split_coord hs hs' (0 : Fin 3) hf]
  simp only [Fin.insertNth_zero']
  rw [integral_split_coord hs hs' (0 : Fin 2) h2]
  simp only [Fin.insertNth_zero']
  have hz (z : Fin 1 → ℝ) : ![z 0] = z := by
    ext i
    fin_cases i
    rfl
  have he : Continuous (fun z : ℝ => ![z]) := by
    apply continuous_pi
    intro i
    fin_cases i
    exact continuous_id
  calc
    _ = ∫ z : Fin 1 → ℝ, ∫ y, ∫ t, f (![t,y,z 0]) ∂coordinateLaw s ∂coordinateLaw s
        ∂inputLaw 1 s := by
      congr 1
      funext z
      conv_lhs => rw [← hz z]
      rfl
    _ = _ := marginal_integral hs hs' 0 (h1.comp he)

/-- Closed-unit-interval average against Lebesgue measure of mass one. -/
private def unitAvg (f : ℝ → ℝ) : ℝ := ∫ t in 0..1, f t

private theorem continuous_unitAvg {A : Type*} [TopologicalSpace A] [T2Space A]
    [FirstCountableTopology A] [LocallyCompactSpace A]
    {f : A × ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x => unitAvg (fun t => f (x, t))) := by
  simp_rw [unitAvg, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun x t => f (x, t)) hf isCompact_Icc

private theorem unitAvg_le_const {f : ℝ → ℝ} (hf : Continuous f) (C : ℝ)
    (h : ∀ t ∈ Icc 0 1, f t ≤ C) : unitAvg f ≤ C := by
  have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hf.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1) h
  simpa [unitAvg] using hm

private theorem continuous_pair_slice {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (z : ℝ) : Continuous (f z) :=
  hf.comp (continuous_const.prodMk continuous_id)

private theorem integral_coord_linear {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    (∫ x, a * f x + b * g x ∂coordinateLaw s) =
      a * (∫ x, f x ∂coordinateLaw s) + b * (∫ x, g x ∂coordinateLaw s) := by
  letI := coordinateLaw_probability hs hs'
  have fi := continuous_integrable_on_support isCompact_Icc (coordinateLaw_ae_unit s) hf
  have gi := continuous_integrable_on_support isCompact_Icc (coordinateLaw_ae_unit s) hg
  rw [integral_add (fi.const_mul _) (gi.const_mul _), integral_const_mul, integral_const_mul]

private theorem integral_triple_mixture {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂inputLaw 3 s) =
      s * pairExpectation s (fun z y => f ![0, y, z]) +
      (1 - s) * pairExpectation s (fun z y => unitAvg (fun t => f ![t, y, z])) := by
  let g : ℝ → ℝ → ℝ := fun z y => f ![0, y, z]
  let h : ℝ → ℝ → ℝ := fun z y => unitAvg (fun t => f ![t, y, z])
  have hv : Continuous (fun p : (ℝ × ℝ) × ℝ => ![p.2, p.1.2, p.1.1]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_snd
    · exact continuous_snd.comp continuous_fst
    · exact continuous_fst.comp continuous_fst
  have hhv := hf.comp hv
  have hg : Continuous (Function.uncurry g) :=
    hhv.comp (continuous_id.prodMk continuous_const)
  have hh : Continuous (Function.uncurry h) := continuous_unitAvg hhv
  change (∫ x, f x ∂inputLaw 3 s) = s * pairExpectation s g + (1 - s) * pairExpectation s h
  rw [integral_coords_three hs hs' hf, ← integral_pair_mixture hs hs' hg,
    ← integral_pair_mixture hs hs' hh]
  have he (z y : ℝ) : (∫ t, f ![t, y, z] ∂coordinateLaw s) =
      s * g z y + (1 - s) * h z y :=
    integral_coordinateLaw hs hs' (hhv.comp (continuous_const (y := (z, y)) |>.prodMk continuous_id))
  simp_rw [he, integral_coord_linear hs hs' (continuous_pair_slice hg _)
    (continuous_pair_slice hh _)]
  exact integral_coord_linear hs hs' (continuous_coord_integral hg hs hs')
    (continuous_coord_integral hh hs hs') s (1 - s)

private def trialSignal (x y z : ℝ) : ℝ := 12 / 13 * x + 5 / 13 * y - z

private def trialComponents (x y z : ℝ) : ℝ :=
  (x - MAIS.relu (12 / 13 * trialSignal x y z - 35 / 676)) ^ 2 +
    (y - MAIS.relu (5 / 13 * trialSignal x y z)) ^ 2 +
    (z - MAIS.relu (-trialSignal x y z)) ^ 2

private theorem trial_components (x y z : ℝ) :
    loss trialWeight trialBias ![x,y,z] = trialComponents x y z := by
  unfold loss prediction trialWeight trialBias trialComponents trialSignal
  simp [Fin.sum_univ_succ, sub_eq_add_neg, add_assoc, neg_div]

private theorem trialComponents_zero : trialComponents 0 0 0 = 0 := by
  norm_num [trialComponents, trialSignal, MAIS.relu, max_eq_left]

private theorem trialComponents_cube {x y z : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    trialComponents x y z ≤ 4 := by
  have hb : trialSignal x y z ≤ 17 / 13 := by
    unfold trialSignal
    linarith [hx.2, hy.2, hz.1]
  have ha : -1 ≤ trialSignal x y z := by
    unfold trialSignal
    linarith [hx.1, hy.1, hz.2]
  have hp : MAIS.relu (12 / 13 * trialSignal x y z - 35 / 676) ≤ 5 / 4 := by
    apply max_le (by norm_num)
    linarith
  have hq : MAIS.relu (5 / 13 * trialSignal x y z) ≤ 1 := by
    apply max_le (by norm_num)
    linarith
  have hr : MAIS.relu (-trialSignal x y z) ≤ 1 := by
    apply max_le (by norm_num)
    linarith
  have err {v p C : ℝ} (hv : v ∈ Icc 0 1) (hp₀ : 0 ≤ p) (hC : 1 ≤ C)
      (hpC : p ≤ C) : (v - p) ^ 2 ≤ C ^ 2 := by
    apply (sq_le_sq).2
    rw [abs_of_nonneg (zero_le_one.trans hC)]
    exact abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
  unfold trialComponents
  exact (add_le_add (add_le_add (err hx (le_max_left 0 _) (by norm_num) hp)
    (err hy (le_max_left 0 _) le_rfl hq)) (err hz (le_max_left 0 _) le_rfl hr)).trans (by norm_num)

private theorem relu_sq_error_le {x p : ℝ} (hx : 0 ≤ x) :
    (x - MAIS.relu p) ^ 2 ≤ (x - p) ^ 2 := by
  rcases le_or_gt 0 p with hp | hp
  · simp [MAIS.relu, max_eq_right hp]
  · rw [MAIS.relu, max_eq_left hp.le, sub_zero]
    nlinarith [mul_nonneg hx (neg_nonneg.mpr hp.le), sq_nonneg p]

private def firstUpper (t : ℝ) : ℝ :=
  (t - (144 / 169 * t - 35 / 676)) ^ 2 + (60 / 169 * t) ^ 2

private def secondUpper (t : ℝ) : ℝ :=
  (60 / 169 * t - 35 / 676) ^ 2 + (t - 25 / 169 * t) ^ 2

private theorem trial_single_first {t : ℝ} (ht : 0 ≤ t) :
    trialComponents t 0 0 ≤ firstUpper t := by
  have hSignal : trialSignal t 0 0 = 12 / 13 * t := by simp [trialSignal]
  have h₂ : 0 ≤ (5 / 13 : ℝ) * (12 / 13 * t) := by positivity
  have h₃ : -(12 / 13 * t) ≤ 0 := by linarith
  unfold trialComponents firstUpper
  rw [hSignal]
  simp only [MAIS.relu, max_eq_right h₂, max_eq_left h₃, sub_self, zero_pow (by decide : 2 ≠ 0),
    add_zero]
  have hh := relu_sq_error_le (p := 12 / 13 * (12 / 13 * t) - 35 / 676) ht
  unfold MAIS.relu at hh
  convert add_le_add_right hh ((0 - 5 / 13 * (12 / 13 * t)) ^ 2) using 1; ring

private theorem trial_single_second {t : ℝ} (ht : 0 ≤ t) :
    trialComponents 0 t 0 ≤ secondUpper t := by
  have hSignal : trialSignal 0 t 0 = 5 / 13 * t := by simp [trialSignal]
  have h₂ : 0 ≤ (5 / 13 : ℝ) * (5 / 13 * t) := by positivity
  have h₃ : -(5 / 13 * t) ≤ 0 := by linarith
  unfold trialComponents secondUpper
  rw [hSignal]
  simp only [MAIS.relu, max_eq_right h₂, max_eq_left h₃, sub_self, zero_pow (by decide : 2 ≠ 0),
    add_zero]
  have hh := relu_sq_error_le (p := 12 / 13 * (5 / 13 * t) - 35 / 676) (x := 0) le_rfl
  unfold MAIS.relu at hh
  convert add_le_add_right hh ((t - 5 / 13 * (5 / 13 * t)) ^ 2) using 1; ring

private theorem trial_single_third {t : ℝ} (ht : 0 ≤ t) :
    trialComponents 0 0 t = 0 := by
  have hSignal : trialSignal 0 0 t = -t := by simp [trialSignal]
  unfold trialComponents
  rw [hSignal]
  have h₁ : (12 / 13 : ℝ) * (-t) - 35 / 676 ≤ 0 := by linarith
  have h₂ : (5 / 13 : ℝ) * (-t) ≤ 0 := by linarith
  simp only [MAIS.relu, max_eq_left h₁, max_eq_left h₂, neg_neg, max_eq_right ht,
    sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]

private theorem unitAvg_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc 0 1, f t ≤ g t) : unitAvg f ≤ unitAvg g :=
  intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) h

private theorem unitAvg_quadratic (A B C : ℝ) :
    unitAvg (fun t => A * t ^ 2 + B * t + C) = A / 3 + B / 2 + C := by
  unfold unitAvg
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

private theorem singleton_total :
    unitAvg (fun t => trialComponents t 0 0) +
      unitAvg (fun t => trialComponents 0 t 0) +
      unitAvg (fun t => trialComponents 0 0 t) ≤ 1 / 3 - gamma := by
  have hf : unitAvg (fun t => trialComponents t 0 0) ≤ unitAvg firstUpper := by
    apply unitAvg_mono (by unfold trialComponents trialSignal MAIS.relu; fun_prop)
      (by unfold firstUpper; fun_prop)
    intro t ht
    exact trial_single_first ht.1
  have hs : unitAvg (fun t => trialComponents 0 t 0) ≤ unitAvg secondUpper := by
    apply unitAvg_mono (by unfold trialComponents trialSignal MAIS.relu; fun_prop)
      (by unfold secondUpper; fun_prop)
    intro t ht
    exact trial_single_second ht.1
  have ht : unitAvg (fun t => trialComponents 0 0 t) = 0 := by
    unfold unitAvg
    calc
      _ = ∫ t in 0..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        exact trial_single_third ht.1
      _ = _ := by simp
  have h1 : firstUpper = fun t =>
      ((25 / 169) ^ 2 + (60 / 169) ^ 2) * t ^ 2 +
        (2 * (25 / 169) * (35 / 676)) * t + (35 / 676) ^ 2 := by
    funext t
    unfold firstUpper
    ring
  have h2 : secondUpper = fun t =>
      ((144 / 169) ^ 2 + (60 / 169) ^ 2) * t ^ 2 -
        (2 * (60 / 169) * (35 / 676)) * t + (35 / 676) ^ 2 := by
    funext t
    unfold secondUpper
    ring
  rw [h1, unitAvg_quadratic] at hf
  rw [h2] at hs
  simp only [sub_eq_add_neg, ← neg_mul] at hs
  rw [unitAvg_quadratic] at hs
  rw [ht]
  unfold gamma
  linarith

private theorem unitAvg₂_le_const {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (C : ℝ)
    (h : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, f x y ≤ C) :
    unitAvg (fun x => unitAvg (f x)) ≤ C := by
  apply unitAvg_le_const (continuous_unitAvg hf)
  intro x hx
  exact unitAvg_le_const (continuous_pair_slice hf x) C (h x hx)

private theorem unitAvg₃_le_const {f : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.1.2 p.2)) (C : ℝ)
    (h : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, ∀ z ∈ Icc 0 1, f x y z ≤ C) :
    unitAvg (fun x => unitAvg (fun y => unitAvg (f x y))) ≤ C := by
  apply unitAvg₂_le_const (f := fun x y => unitAvg (f x y)) (continuous_unitAvg hf)
  intro x hx y hy
  exact unitAvg_le_const (hf.comp (continuous_const (y := (x, y)) |>.prodMk continuous_id))
    C (h x hx y hy)

/-- Cubic bound before discarding the negative terms from the mixture masses. -/
theorem trial_risk_mixture_bound {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    risk q trialWeight trialBias ≤
      q * (1 - q) ^ 2 * (1 / 3 - gamma) + 4 * (3 * (1 - q) * q ^ 2 + q ^ 3) := by
  let s := 1 - q
  have hs : 0 ≤ s := sub_nonneg.mpr hq'
  have hs' : s ≤ 1 := sub_le_self _ hq
  have hsq : 1 - s = q := by dsimp [s]; ring
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  let singles := unitAvg (fun t => trialComponents t 0 0) +
    unitAvg (fun t => trialComponents 0 t 0) + unitAvg (fun t => trialComponents 0 0 t)
  let doubles := unitAvg (fun y => unitAvg (fun x => trialComponents x y 0)) +
    unitAvg (fun z => unitAvg (fun x => trialComponents x 0 z)) +
    unitAvg (fun z => unitAvg (fun y => trialComponents 0 y z))
  let triple := unitAvg (fun z => unitAvg (fun y => unitAvg (fun x => trialComponents x y z)))
  have hD1 : unitAvg (fun y => unitAvg (fun x => trialComponents x y 0)) ≤ 4 :=
    unitAvg₂_le_const (f := fun y x => trialComponents x y 0)
      (by unfold Function.uncurry trialComponents trialSignal MAIS.relu; fun_prop)
      4 (fun _ hy _ hx => trialComponents_cube hx hy h0)
  have hD2 : unitAvg (fun z => unitAvg (fun x => trialComponents x 0 z)) ≤ 4 :=
    unitAvg₂_le_const (f := fun z x => trialComponents x 0 z)
      (by unfold Function.uncurry trialComponents trialSignal MAIS.relu; fun_prop)
      4 (fun _ hz _ hx => trialComponents_cube hx h0 hz)
  have hD3 : unitAvg (fun z => unitAvg (fun y => trialComponents 0 y z)) ≤ 4 :=
    unitAvg₂_le_const (f := fun z y => trialComponents 0 y z)
      (by unfold Function.uncurry trialComponents trialSignal MAIS.relu; fun_prop)
      4 (fun _ hz _ hy => trialComponents_cube h0 hy hz)
  have hT : triple ≤ 4 :=
    unitAvg₃_le_const (f := fun z y x => trialComponents x y z)
      (by unfold trialComponents trialSignal MAIS.relu; fun_prop)
      4 (fun _ hz _ hy _ hx => trialComponents_cube hx hy hz)
  have hS : singles ≤ 1 / 3 - gamma := singleton_total
  have hD : doubles ≤ 3 * 4 := by dsimp [doubles]; linarith
  have hexpand : risk q trialWeight trialBias =
      q * s ^ 2 * singles + s * q ^ 2 * doubles + q ^ 3 * triple := by
    unfold risk
    change (∫ x, loss trialWeight trialBias x ∂inputLaw 3 s) = _
    rw [integral_triple_mixture hs hs' (continuous_loss trialWeight trialBias)]
    simp only [trial_components, pairExpectation, hsq, trialComponents_zero, mul_zero, zero_add]
    dsimp [singles, doubles, triple, unitAvg]
    ring
  rw [hexpand]
  calc
    _ ≤ q * s ^ 2 * (1 / 3 - gamma) + s * q ^ 2 * (3 * 4) + q ^ 3 * 4 :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hS (by positivity))
        (mul_le_mul_of_nonneg_left hD (by positivity)))
        (mul_le_mul_of_nonneg_left hT (by positivity))
    _ = _ := by dsimp [s]; ring

/-- Quadratic upper bound for the population loss of the biased triple. -/
theorem trial_risk_bound {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    risk q trialWeight trialBias ≤ q * (1 / 3 - gamma) + 12 * q ^ 2 := by
  apply (trial_risk_mixture_bound hq hq').trans
  have hs : 0 ≤ 1 - q := sub_nonneg.mpr hq'
  have hp : (1 - q) ^ 2 ≤ (1 : ℝ) := by
    simpa only [one_pow] using (sq_le_sq₀ hs zero_le_one).2 (by linarith)
  have hg : 0 ≤ 1 / 3 - gamma := by norm_num [gamma]
  have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hq) hg
  have hB : 4 * (3 * (1 - q) * q ^ 2 + q ^ 3) ≤ 12 * q ^ 2 := by
    nlinarith [pow_nonneg hq 3]
  linarith

/-- Variance of one sparse-uniform feature at activation probability q. -/
def featureVariance (q : ℝ) : ℝ := q / 3 - q ^ 2 / 4

private theorem integral_constant_prediction {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (b : ℝ) :
    (∫ x, (x - b) ^ 2 ∂coordinateLaw (1 - q)) = featureVariance q + (b - q / 2) ^ 2 := by
  rw [integral_coordinateLaw (sub_nonneg.mpr hq') (sub_le_self _ hq) (by fun_prop)]
  have he : (fun x : ℝ => (x - b) ^ 2) = fun x => 1 * x ^ 2 + (-2 * b) * x + b ^ 2 := by
    funext x
    ring
  change (1 - q) * (0 - b) ^ 2 + (1 - (1 - q)) * unitAvg (fun x => (x - b) ^ 2) = _
  rw [he, unitAvg_quadratic]
  unfold featureVariance
  ring

private theorem row_error_ge_variance {m : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (i : Fin m) (b : ℝ) :
    featureVariance q ≤ ∫ x, (x i - b) ^ 2 ∂inputLaw m (1 - q) := by
  rw [marginal_integral (sub_nonneg.mpr hq') (sub_le_self _ hq) i
    (f := fun x => (x - b) ^ 2) (by fun_prop),
    integral_constant_prediction hq hq']
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Any collection of constant output rows costs at least its size times the
single-feature variance. The other rows can use arbitrary continuous predictors. -/
theorem constant_rows_lower {m : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (p : (Fin m → ℝ) → Fin m → ℝ) (hp : ∀ i, Continuous (fun x => p x i))
    (rows : Finset (Fin m)) (b : Fin m → ℝ)
    (hrows : ∀ i ∈ rows, ∀ x, p x i = b i) :
    (rows.card : ℝ) * featureVariance q ≤
      ∫ x, ∑ i, (x i - p x i) ^ 2 ∂inputLaw m (1 - q) := by
  have hInt (i : Fin m) : Integrable (fun x => (x i - p x i) ^ 2) (inputLaw m (1 - q)) := by
    apply input_integrable (sub_nonneg.mpr hq') (sub_le_self _ hq)
    have := hp i
    fun_prop
  rw [integral_finset_sum _ (fun i _ => hInt i)]
  calc
    _ = ∑ i ∈ rows, featureVariance q := by simp
    _ ≤ ∑ i ∈ rows, ∫ x, (x i - p x i) ^ 2 ∂inputLaw m (1 - q) := by
      apply Finset.sum_le_sum
      intro i hi
      simp_rw [hrows i hi]
      exact row_error_ge_variance hq hq' i (b i)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ rows)
      (fun _ _ _ => integral_nonneg (fun _ => sq_nonneg _))

/-- Dropping a column in the tied scalar model forces its row to be constant. -/
theorem dropped_column_lower {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    {w b : Fin 3 → ℝ} {i : Fin 3} (hi : w i = 0) :
    featureVariance q ≤ risk q w b := by
  have h := constant_rows_lower hq hq' (prediction w b)
    (fun i => by unfold prediction MAIS.relu; fun_prop)
    {i} (fun j => MAIS.relu (b j)) (by
      intro j hj x
      have hji : j = i := Finset.mem_singleton.mp hj
      subst j
      simp [prediction, hi])
  simpa [risk, loss] using h

/-- The explicit gap against every dictionary with a dropped column. -/
theorem dropped_column_gap {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    {w b : Fin 3 → ℝ} {i : Fin 3} (hi : w i = 0) :
    q * gamma - (49 / 4) * q ^ 2 ≤ risk q w b - risk q trialWeight trialBias := by
  have h := dropped_column_lower hq hq' (b := b) hi
  unfold featureVariance at h
  linarith [trial_risk_bound hq hq']

/-- Every dictionary with loss at most the trial loss stores all three columns.
Consequently any global minimizer, if attained, stores all three. -/
theorem all_three_of_risk_le_trial {q : ℝ} (hq : 0 < q) (hq' : q < gamma / (49 / 4))
    {w b : Fin 3 → ℝ}
    (h : risk q w b ≤ risk q trialWeight trialBias) : ∀ i, w i ≠ 0 := by
  have hg : gamma / (49 / 4) ≤ (1 : ℝ) := by norm_num [gamma]
  have hq₁ := hq'.le.trans hg
  have hgpos : 0 < q * gamma - (49 / 4) * q ^ 2 := by
    have hineq : 0 < gamma - (49 / 4) * q := by linarith
    nlinarith [mul_pos hq hineq]
  intro i hi
  have hgap := dropped_column_gap hq.le hq₁ (b := b) hi
  linarith

/-- A global minimizer at the rational activation probability uses all columns. -/
theorem all_three_at_one_in_ten_thousand {w b : Fin 3 → ℝ}
    (hmin : ∀ u c, risk (1 / 10000) w b ≤ risk (1 / 10000) u c) :
    ∀ i, w i ≠ 0 :=
  all_three_of_risk_le_trial (by norm_num) (by norm_num [gamma]) (hmin trialWeight trialBias)

/-- The trial itself has three nonzero weights. -/
theorem trial_stores_all (i : Fin 3) : trialWeight i ≠ 0 := by
  fin_cases i <;> norm_num [trialWeight]

/-- The tied model for arbitrary visible and hidden dimensions. -/
def tiedPrediction {m n : ℕ} (w : Fin n → Fin m → ℝ) (b x : Fin m → ℝ)
    (i : Fin m) : ℝ :=
  MAIS.relu ((∑ a, w a i * (∑ j, w a j * x j)) + b i)

/-- Population risk for a tied matrix, with or without the one-wire constraint. -/
def tiedRisk {m n : ℕ} (q : ℝ) (w : Fin n → Fin m → ℝ) (b : Fin m → ℝ) : ℝ :=
  ∫ x, ∑ i, (x i - tiedPrediction w b x i) ^ 2 ∂inputLaw m (1 - q)

/-- Indices of the identically zero columns. -/
noncomputable def zeroColumns {m n : ℕ} (w : Fin n → Fin m → ℝ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => ∀ a, w a i = 0)

theorem tiedRisk_one_axis (q : ℝ) (w b : Fin 3 → ℝ) :
    tiedRisk q (fun _ : Fin 1 => w) b = risk q w b := by
  simp only [tiedRisk, tiedPrediction, Fin.sum_univ_one, risk, loss, prediction]

/-- A matrix with k zero columns pays at least k times the feature variance. -/
theorem tied_zero_columns_lower {m n : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (w : Fin n → Fin m → ℝ) (b : Fin m → ℝ) :
    ((zeroColumns w).card : ℝ) * featureVariance q ≤ tiedRisk q w b := by
  refine constant_rows_lower hq hq' (tiedPrediction w b) ?_
    (zeroColumns w) (fun i => MAIS.relu (b i)) ?_
  · intro i
    unfold tiedPrediction MAIS.relu
    fun_prop
  · intro i hi x
    have hz : ∀ a, w a i = 0 := (Finset.mem_filter.mp hi).2
    simp [tiedPrediction, hz]

private theorem variance_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) : 0 ≤ featureVariance q := by
  have h : 0 ≤ q * (1 - q) := mul_nonneg hq (sub_nonneg.mpr hq')
  unfold featureVariance
  nlinarith

/-- If a tied trial beats the variance floor for at most 2n stored columns,
any dictionary with risk at most that trial must store at least 2n+1. -/
theorem support_count_of_risk_lt_floor {m n : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (w : Fin n → Fin m → ℝ) (b : Fin m → ℝ)
    (h : tiedRisk q w b < ((m - 2 * n : ℕ) : ℝ) * featureVariance q) :
    2 * n + 1 ≤ m - (zeroColumns w).card := by
  by_contra! hcard
  have hc : (zeroColumns w).card ≤ m := by
    simpa using Finset.card_le_univ (zeroColumns w)
  have hz : m - 2 * n ≤ (zeroColumns w).card := by omega
  have hzc : ((m - 2 * n : ℕ) : ℝ) ≤ ((zeroColumns w).card : ℝ) := by exact_mod_cast hz
  have hfloor := mul_le_mul_of_nonneg_right hzc (variance_nonneg hq hq')
  exact (not_le_of_gt h) (hfloor.trans (tied_zero_columns_lower hq hq' w b))

/-- At m = 2n+1 the strict variance threshold forces every column to be nonzero. -/
theorem all_columns_of_risk_lt_variance {n : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (w : Fin n → Fin (2 * n + 1) → ℝ) (b : Fin (2 * n + 1) → ℝ)
    (h : tiedRisk q w b < featureVariance q) : ∀ i, ∃ a, w a i ≠ 0 := by
  have h' : tiedRisk q w b < (((2 * n + 1) - 2 * n : ℕ) : ℝ) * featureVariance q := by
    simpa using h
  have hc := support_count_of_risk_lt_floor hq hq' w b h'
  intro i
  by_contra! hi
  have hmem : i ∈ zeroColumns w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have hcpos := Finset.card_pos.mpr ⟨i, hmem⟩
  omega

/-- The scalar infimum is strictly below the floor for losing a feature,
throughout the explicit sparsity interval, independently of attainment. -/
theorem one_axis_infimum_lt_variance {q : ℝ} (hq : 0 < q) (hq' : q < gamma / (49 / 4)) :
    sInf {r : ℝ | ∃ w b, r = risk q w b} < featureVariance q := by
  have hBdd : BddBelow {r : ℝ | ∃ w b, r = risk q w b} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, b, rfl⟩
    exact integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hTrial : sInf {r : ℝ | ∃ w b, r = risk q w b} ≤ risk q trialWeight trialBias :=
    csInf_le hBdd ⟨trialWeight, trialBias, rfl⟩
  have hg : gamma / (49 / 4) ≤ (1 : ℝ) := by norm_num [gamma]
  have hGain : 0 < q * gamma - (49 / 4) * q ^ 2 := by
    have h : 0 < gamma - (49 / 4) * q := by linarith
    nlinarith [mul_pos hq h]
  have hBound := trial_risk_bound hq.le (hq'.le.trans hg)
  unfold featureVariance
  linarith

/-- An exact positive lower bound on the loss gap at the rational witness. -/
theorem dropped_column_gap_at_one_in_ten_thousand {w b : Fin 3 → ℝ} {i : Fin 3}
    (hi : w i = 0) :
    (4725511 : ℝ) / 11424400000000 ≤
      risk (1 / 10000) w b - risk (1 / 10000) trialWeight trialBias := by
  have h := dropped_column_gap (q := 1 / 10000) (by norm_num) (by norm_num) (b := b) hi
  norm_num [gamma] at h ⊢
  linarith

/-- At least one hidden axis carries three columns when a tied dictionary
falls below the floor for using at most two columns per axis on average. -/
theorem axis_with_three_columns {m n : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hn : 0 < n) (w : Fin n → Fin m → ℝ) (b : Fin m → ℝ)
      (h : tiedRisk q w b < ((m - 2 * n : ℕ) : ℝ) * featureVariance q) :
    ∃ a : Fin n, 3 ≤ (Finset.univ.filter (fun i => w a i ≠ 0)).card := by
  classical
  let support := Finset.univ \ zeroColumns w
  have hmem (i : Fin m) (hi : i ∈ support) : ∃ a, w a i ≠ 0 := by
    by_contra! hall
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
  let axis (i : Fin m) : Fin n := if h : i ∈ support then (hmem i h).choose else ⟨0, hn⟩
  have ha (i : Fin m) (hi : i ∈ support) : w (axis i) i ≠ 0 := by
    simpa only [axis, dif_pos hi] using (hmem i hi).choose_spec
  have hc : 2 * n + 1 ≤ support.card := by
    simp only [support, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    exact support_count_of_risk_lt_floor hq hq' w b h
  obtain ⟨a, haCount⟩ : ∃ a : Fin n, 2 < (support.filter (fun i => axis i = a)).card := by
    by_contra! hSmall
    have hSum := Finset.card_eq_sum_card_fiberwise (f := axis) (s := support)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    have hUpper : (∑ a : Fin n, (support.filter (fun i => axis i = a)).card) ≤ n * 2 :=
      calc
        _ ≤ ∑ _a : Fin n, 2 := Finset.sum_le_sum (fun a _ => hSmall a)
        _ = _ := by simp
    rw [← hSum] at hUpper
    omega
  have hSubset : support.filter (fun i => axis i = a) ⊆
      Finset.univ.filter (fun i => w a i ≠ 0) := by
    intro i hi
    obtain ⟨hi, hia⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia ▸ ha i hi⟩
  exact ⟨a, (Nat.succ_le_of_lt haCount).trans (Finset.card_le_card hSubset)⟩

#print axioms trial_risk_mixture_bound
#print axioms trial_risk_bound
#print axioms tiedRisk_one_axis
#print axioms constant_rows_lower
#print axioms dropped_column_lower
#print axioms dropped_column_gap
#print axioms all_three_of_risk_le_trial
#print axioms all_three_at_one_in_ten_thousand
#print axioms trial_stores_all
#print axioms tied_zero_columns_lower
#print axioms support_count_of_risk_lt_floor
#print axioms all_columns_of_risk_lt_variance
#print axioms one_axis_infimum_lt_variance
#print axioms dropped_column_gap_at_one_in_ten_thousand
#print axioms axis_with_three_columns

end

end MAIS.ExtraStorage
