module

public import MAISTiltedPair
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# MAIS O48(1) on the finite product probability space
-/

open MeasureTheory Set
open scoped BigOperators Interval

namespace MAIS.AlignmentFrontier

noncomputable section

/-- The sparse-uniform law, with Lebesgue mass one on the closed unit interval. -/
def coordinateLaw (s : ℝ) : Measure ℝ :=
  ENNReal.ofReal s • Measure.dirac 0 +
    ENNReal.ofReal (1 - s) • (volume.restrict (Icc 0 1))

private theorem coordinateLaw_probability {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    IsProbabilityMeasure (coordinateLaw s) := by
  constructor
  simp only [coordinateLaw, add_apply, smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_add hs (sub_nonneg.mpr hs')]
  norm_num

private theorem coordinateLaw_ae_unit (s : ℝ) :
    ∀ᵐ x ∂coordinateLaw s, x ∈ Icc 0 1 := by
  rw [ae_iff]
  change coordinateLaw s (Icc (0 : ℝ) 1)ᶜ = 0
  simp only [coordinateLaw, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Icc.compl,
    Set.indicator_of_notMem (by simp : (0 : ℝ) ∉ (Icc (0 : ℝ) 1)ᶜ),
    mul_zero, Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty,
    add_zero]

/-- The product law of the input coordinates. -/
def inputLaw (m : ℕ) (s : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ => coordinateLaw s

private theorem inputLaw_ae_unit (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∀ᵐ x ∂inputLaw m s, x ∈ Icc (0 : Fin m → ℝ) 1 := by
  let := coordinateLaw_probability hs hs'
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
  let := coordinateLaw_probability hs hs'
  let : IsProbabilityMeasure (inputLaw m s) := by unfold inputLaw; infer_instance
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

private theorem integral_constant_prediction {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (a : ℝ) :
    (∫ x, (x - a)^2 ∂coordinateLaw s) = variance s + (a - (1 - s) / 2)^2 := by
  rw [integral_coordinateLaw hs hs' (by fun_prop)]
  have h : (fun x : ℝ => (x - a) ^ 2) = fun x => x ^ 2 - (2 * a) * x + a ^ 2 := by
    funext x
    ring
  rw [h, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const]
  simp only [sub_zero, one_smul]
  unfold variance
  ring

private theorem marginal_integral {m : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (i : Fin m) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f (x i) ∂inputLaw m s) = ∫ x, f x ∂coordinateLaw s := by
  let := coordinateLaw_probability hs hs'
  have hp := measurePreserving_eval (fun _ : Fin m => coordinateLaw s) i
  rw [← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable).symm


/-- Split the finite product into one coordinate and the remaining coordinates. -/
private theorem integral_split_coord {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (i : Fin (n + 1)) {f : (Fin (n + 1) → ℝ) → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂inputLaw (n + 1) s) =
      ∫ y, ∫ t, f (Fin.insertNth i t y) ∂coordinateLaw s ∂inputLaw n s := by
  let := coordinateLaw_probability hs hs'
  let : IsProbabilityMeasure (inputLaw n s) := by unfold inputLaw; infer_instance
  let eqv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hp : MeasurePreserving eqv ((coordinateLaw s).prod (inputLaw n s))
      (inputLaw (n + 1) s) :=
    (measurePreserving_piFinSuccAbove (fun _ => coordinateLaw s) i).symm _
  have hint : Integrable (fun z => f (eqv z)) ((coordinateLaw s).prod (inputLaw n s)) :=
    (hp.integrable_comp_emb eqv.measurableEmbedding).2 (input_integrable hs hs' hf)
  exact (hp.integral_comp' f).symm.trans (integral_prod_symm _ hint)

private theorem integral_pair_eval {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (i j : Fin (n + 1)) (hij : i ≠ j) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    (∫ x, f (x i) (x j) ∂inputLaw (n + 1) s) =
      ∫ y, ∫ t, f t y ∂coordinateLaw s ∂coordinateLaw s := by
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
  subst j
  have hpair : Continuous (fun x : Fin (n + 1) → ℝ => f (x i) (x (i.succAbove l))) :=
    show Continuous (Function.uncurry f ∘ fun x : Fin (n + 1) → ℝ => (x i, x (i.succAbove l))) from
      hf.comp ((continuous_apply i).prodMk (continuous_apply (i.succAbove l)))
  rw [integral_split_coord hs hs' i hpair]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  apply marginal_integral hs hs' l (f := fun y => ∫ t, f t y ∂coordinateLaw s)
  have hcont : Continuous (Function.uncurry (fun y t => f t y)) :=
    hf.comp continuous_swap
  rw [show (fun y => ∫ t, f t y ∂coordinateLaw s) =
      fun y => s * f 0 y + (1 - s) * (∫ t in 0..1, f t y) by
        funext y
        exact integral_coordinateLaw hs hs' (hf.comp (continuous_id.prodMk continuous_const))]
  have hI : Continuous (fun y => ∫ t in (0 : ℝ)..1, f t y) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous (μ := volume) hcont isCompact_Icc
  exact (continuous_const.mul (hf.comp (continuous_const.prodMk continuous_id))).add (continuous_const.mul hI)

private theorem integral_pair_mixture {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ y, ∫ x, f x y ∂coordinateLaw s ∂coordinateLaw s) = pairExpectation s f := by
  let g (p : ℝ × ℝ) := f p.1 p.2
  let := coordinateLaw_probability hs hs'
  have hK : ∀ᵐ p ∂(coordinateLaw s).prod (coordinateLaw s),
      p ∈ (Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1) := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
    filter_upwards [coordinateLaw_ae_unit s] with x hx
    filter_upwards [coordinateLaw_ae_unit s] with y hy
    exact ⟨hx, hy⟩
  have hgi : Integrable g ((coordinateLaw s).prod (coordinateLaw s)) :=
    continuous_integrable_on_support (isCompact_Icc.prod isCompact_Icc) hK hf
  rw [← integral_prod_symm g hgi, integral_prod g hgi]
  have hfirst : Continuous (fun x => f x 0) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have hsecond : Continuous (fun y => f 0 y) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hinner : Continuous (fun x => ∫ y in 0..1, f x y) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous (μ := volume) hf isCompact_Icc
  have heval (x : ℝ) :
      (∫ y, g (x,y) ∂coordinateLaw s) =
        s * f x 0 + (1 - s) * (∫ y in 0..1, f x y) :=
    integral_coordinateLaw hs hs' (hf.comp (continuous_const.prodMk continuous_id))
  simp_rw [heval]
  have hL : Continuous (fun x => s * f x 0) := continuous_const.mul hfirst
  have hR : Continuous (fun x => (1 - s) * ∫ y in (0 : ℝ)..1, f x y) := continuous_const.mul hinner
  have hLR : Continuous (fun x => s * f x 0 + (1 - s) * ∫ y in (0 : ℝ)..1, f x y) := hL.add hR
  rw [integral_coordinateLaw hs hs' hLR,
    intervalIntegral.integral_add (hL.intervalIntegrable 0 1) (hR.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, pairExpectation]
  ring

/-- A two-layer ReLU autoencoder with arbitrary encoder and decoder biases. -/
structure Parameters (m k : ℕ) where
  encoder : Fin k → Fin m → ℝ
  hiddenBias : Fin k → ℝ
  decoder : Fin m → Fin k → ℝ
  outputBias : Fin m → ℝ

def hidden {m k : ℕ} (p : Parameters m k) (x : Fin m → ℝ) (j : Fin k) : ℝ :=
  relu ((∑ i, p.encoder j i * x i) + p.hiddenBias j)

def reconstruct {m k : ℕ} (p : Parameters m k) (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  relu ((∑ j, p.decoder i j * hidden p x j) + p.outputBias i)

def squaredError {m k : ℕ} (p : Parameters m k) (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  (x i - reconstruct p x i)^2

def populationLoss {m k : ℕ} (s : ℝ) (p : Parameters m k) : ℝ :=
  ∫ x, ∑ i, squaredError p x i ∂inputLaw m s

private theorem continuous_reconstruct {m k : ℕ} (p : Parameters m k) (i : Fin m) :
    Continuous (fun x => reconstruct p x i) := by
  unfold reconstruct hidden relu
  fun_prop

private theorem continuous_squaredError {m k : ℕ} (p : Parameters m k) (i : Fin m) :
    Continuous (fun x => squaredError p x i) := by
  unfold squaredError
  have := continuous_reconstruct p i
  fun_prop

private theorem loss_sum {m k : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (p : Parameters m k) :
    populationLoss s p = ∑ i, ∫ x, squaredError p x i ∂inputLaw m s := by
  exact integral_finsetSum _ (fun i _ => input_integrable hs hs' (continuous_squaredError p i))

private theorem loss_nonneg {m k : ℕ} (s : ℝ) (p : Parameters m k) :
    0 ≤ populationLoss s p :=
  integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- For a nonzero row, an alignment of at least 1 - δ means that a favorite
coordinate accounts for at least that fraction of its squared norm.
Zero rows are allowed, including when the entire encoder vanishes. -/
def Admissible {m k : ℕ} (δ : ℝ) (p : Parameters m k) : Prop :=
  ∀ j, p.encoder j = 0 ∨ ∃ i, (1 - δ) * (∑ l, p.encoder j l ^ 2) ≤ p.encoder j i ^ 2


/-- The alignment of one encoder row, extended by one at a zero row. -/
def rowAlignment {m : ℕ} [NeZero m] (w : Fin m → ℝ) : ℝ := by
  classical
  exact if w = 0 then 1
    else ((Finset.univ.image (fun i => w i ^ 2)).max'
      (Finset.univ_nonempty.image _)) / (∑ i, w i ^ 2)

/-- The weakest nonzero-row alignment, with value one if all rows are zero. -/
def monosemanticity {m k : ℕ} [NeZero m] (p : Parameters m k) : ℝ := by
  classical
  exact (insert 1 (Finset.univ.image (fun j => rowAlignment (p.encoder j)))).min' (by simp)

theorem admissible_iff_monosemanticity {m k : ℕ} [NeZero m]
    {δ : ℝ} (hδ : 0 ≤ δ) (p : Parameters m k) :
    Admissible δ p ↔ 1 - δ ≤ monosemanticity p := by
  classical
  have hrow (j : Fin k) :
      (p.encoder j = 0 ∨ ∃ i, (1 - δ) * (∑ l, p.encoder j l ^ 2) ≤ p.encoder j i ^ 2)
        ↔ 1 - δ ≤ rowAlignment (p.encoder j) := by
    by_cases hz : p.encoder j = 0
    · simp [rowAlignment, hz, hδ]
    · have hden : 0 < ∑ i, p.encoder j i ^ 2 := by
        obtain ⟨i, hi⟩ : ∃ i, p.encoder j i ≠ 0 := by
          by_contra! h
          exact hz (funext h)
        exact (sq_pos_of_ne_zero hi).trans_le
          (Finset.single_le_sum (f := fun l => p.encoder j l ^ 2)
            (fun l _ => sq_nonneg _) (Finset.mem_univ i))
      simp only [hz, false_or, rowAlignment, ite_false, le_div_iff₀ hden]
      let weights := Finset.univ.image (fun i => p.encoder j i ^ 2)
      have hw : weights.Nonempty := Finset.univ_nonempty.image _
      change (∃ i, (1 - δ) * (∑ l, p.encoder j l ^ 2) ≤ p.encoder j i ^ 2)
        ↔ (1 - δ) * (∑ l, p.encoder j l ^ 2) ≤ weights.max' hw
      constructor
      · rintro ⟨i, hi⟩
        have hm : p.encoder j i ^ 2 ∈ weights :=
          Finset.mem_image_of_mem (fun l => p.encoder j l ^ 2) (Finset.mem_univ i)
        exact hi.trans (Finset.le_max' weights _ hm)
      · intro h
        have hm : weights.max' hw ∈ weights := Finset.max'_mem weights hw
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (show weights.max' hw ∈
          Finset.univ.image (fun l => p.encoder j l ^ 2) from hm)
        exact ⟨i, hi.symm ▸ h⟩
  simp only [Admissible, hrow, monosemanticity, Finset.le_min'_iff, Finset.mem_insert,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h x hx
    rcases hx with rfl | ⟨j, rfl⟩
    · linarith
    · exact h j
  · intro h j
    exact h _ (Or.inr ⟨j, rfl⟩)

/-- The loss infimum over all parameter vectors satisfying the alignment budget. -/
def frontier (m k : ℕ) (s δ : ℝ) : ℝ :=
  sInf {a | ∃ p : Parameters m k, Admissible δ p ∧ populationLoss s p = a}


/-- The variational definition agrees with the weakest-row alignment index. -/
theorem frontier_eq_index_inf {m k : ℕ} [NeZero m] (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    frontier m k s δ =
      sInf {a | ∃ p : Parameters m k, 1 - δ ≤ monosemanticity p ∧ populationLoss s p = a} := by
  simp only [frontier, admissible_iff_monosemanticity hδ]

private theorem frontier_bddBelow (m k : ℕ) (s δ : ℝ) :
    BddBelow {a | ∃ p : Parameters m k, Admissible δ p ∧ populationLoss s p = a} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  exact loss_nonneg s p

private theorem admitted_zero_one_coordinate {m k : ℕ} [NeZero m]
    {p : Parameters m k} (hp : Admissible 0 p) :
    ∃ favorite : Fin k → Fin m, ∀ j i, i ≠ favorite j → p.encoder j i = 0 := by
  classical
  have h (j : Fin k) : ∃ i : Fin m, ∀ l ≠ i, p.encoder j l = 0 := by
    rcases hp j with hz | ⟨i, hi⟩
    · exact ⟨0, fun l _ => congrFun hz l⟩
    · refine ⟨i, fun l hl => ?_⟩
      have hlbound : p.encoder j l ^ 2 ≤
          ∑ h ∈ Finset.univ.erase i, p.encoder j h ^ 2 :=
        Finset.single_le_sum (f := fun h => p.encoder j h ^ 2)
          (fun h _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)
      have hsplit := Finset.sum_erase_add Finset.univ (fun h => p.encoder j h ^ 2)
        (Finset.mem_univ i)
      simp only [sub_zero, one_mul] at hi
      nlinarith [sq_nonneg (p.encoder j l)]
  choose favorite hf using h
  exact ⟨favorite, hf⟩

private theorem reconstruct_insertNth {n k : ℕ} (p : Parameters (n + 1) k)
    (i : Fin (n + 1)) (hi : ∀ j, p.encoder j i = 0) (y : Fin n → ℝ) (t : ℝ) :
    reconstruct p (Fin.insertNth i t y) i = reconstruct p (Fin.insertNth i 0 y) i := by
  have hh (j : Fin k) :
      hidden p (Fin.insertNth i t y) j = hidden p (Fin.insertNth i 0 y) j := by
    unfold hidden
    congr 2
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l = i
    · subst l
      simp [hi]
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hl
      simp
  simp only [reconstruct, hh]

private theorem unobserved_error {n k : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (p : Parameters (n + 1) k) (i : Fin (n + 1)) (hi : ∀ j, p.encoder j i = 0) :
    variance s ≤ ∫ x, squaredError p x i ∂inputLaw (n + 1) s := by
  let := coordinateLaw_probability hs hs'
  let : IsProbabilityMeasure (inputLaw n s) := by unfold inputLaw; infer_instance
  rw [integral_split_coord hs hs' i (continuous_squaredError p i)]
  simp_rw [squaredError, Fin.insertNth_apply_same, reconstruct_insertNth p i hi,
    integral_constant_prediction hs hs']
  have hc : Continuous (fun y : Fin n → ℝ => reconstruct p (Fin.insertNth i 0 y) i) :=
    (continuous_reconstruct p i).comp (by
      apply continuous_pi
      intro l
      by_cases hl : l = i
      · subst l
        simpa only [Fin.insertNth_apply_same] using (continuous_const : Continuous (fun _ : Fin n → ℝ => (0 : ℝ)))
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hl
        simpa using (continuous_apply a : Continuous (fun x : Fin n → ℝ => x a)))
  have h := input_integrable (m := n) hs hs'
    (f := fun y => variance s + (reconstruct p (Fin.insertNth i 0 y) i - (1 - s) / 2)^2)
    (by fun_prop)
  calc
    variance s = ∫ _ : Fin n → ℝ, variance s ∂inputLaw n s := by simp
    _ ≤ _ := integral_mono (integrable_const _) h (fun _ => le_add_of_nonneg_right (sq_nonneg _))

/-- A fully monosemantic encoder can observe at most k distinct features.
Each of the remaining coordinates pays at least its own variance. -/
theorem aligned_loss_lower {m k : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {p : Parameters m k} (hp : Admissible 0 p) :
    ((m - k : ℕ) : ℝ) * variance s ≤ populationLoss s p := by
  classical
  cases m with
  | zero => simpa using loss_nonneg s p
  | succ n =>
    obtain ⟨favorite, hf⟩ := admitted_zero_one_coordinate hp
    let observed := Finset.univ.image favorite
    let missing := Finset.univ \ observed
    have hcardObs : observed.card ≤ k := by
      simpa [observed] using Finset.card_image_le (s := Finset.univ) (f := favorite)
    have hcardMiss : n + 1 - k ≤ missing.card := by
      have hc : missing.card = n + 1 - observed.card := by
        simp [missing, Finset.card_sdiff_of_subset (Finset.subset_univ observed)]
      omega
    have hverr : 0 ≤ variance s := by
      unfold variance
      have hq := sub_nonneg.mpr hs'
      positivity
    have hmissing (i : Fin (n + 1)) (hi : i ∈ missing) : ∀ j, p.encoder j i = 0 := by
      intro j
      apply hf
      intro heq
      have hmem : i ∈ observed := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩
      exact (Finset.mem_sdiff.mp hi).2 hmem
    rw [loss_sum hs hs']
    calc
      _ ≤ (missing.card : ℝ) * variance s :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcardMiss) hverr
      _ = ∑ i ∈ missing, variance s := by simp
      _ ≤ ∑ i ∈ missing, ∫ x, squaredError p x i ∂inputLaw (n + 1) s :=
        Finset.sum_le_sum (fun i hi => unobserved_error hs hs' p i (hmissing i hi))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
        integral_nonneg (fun _ => sq_nonneg _))

private def trial {m k : ℕ} (s e : ℝ) (f : Fin k ↪ Fin m) (a : Fin k) (b : Fin m) :
    Parameters m k where
  encoder j i := (if i = f j then 1 else 0) + if j = a ∧ i = b then e else 0
  hiddenBias _ := 0
  decoder i j :=
    if i = f a then (if j = a then 1 / (1 + e ^ 2) else 0)
    else if i = b then (if j = a then e / (1 + e ^ 2) else 0)
    else if j ∈ Finset.univ.filter (fun l => f l = i) then 1 else 0
  outputBias i :=
    if i = f a then tiltedFirst s e 0 else if i = b then tiltedSecond s e 0
    else if i ∈ Set.range f then 0 else (1 - s) / 2

private theorem trial_hidden {m k : ℕ} (s e : ℝ) (f : Fin k ↪ Fin m)
    (a : Fin k) (b : Fin m) (x : Fin m → ℝ) (j : Fin k) :
    hidden (trial s e f a b) x j = relu (x (f j) + if j = a then e * x b else 0) := by
  unfold hidden trial
  simp only [add_zero, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (f j) (fun i => x i)]
  by_cases hj : j = a
  · subst j
    simp
  · simp [hj]

private theorem trial_first {m k : ℕ} (s e : ℝ) (f : Fin k ↪ Fin m)
    (a : Fin k) (b : Fin m) (x : Fin m → ℝ) :
    reconstruct (trial s e f a b) x (f a) =
      relu (tiltedFirst s e (relu (x (f a) + e * x b))) := by
  simp only [reconstruct, trial, ite_eq_left, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ]
  change relu (_ * hidden (trial s e f a b) x a + _) = _
  rw [trial_hidden, ite_eq_left rfl]
  congr 1
  unfold tiltedFirst
  ring

private theorem trial_second {m k : ℕ} (s e : ℝ) (f : Fin k ↪ Fin m)
    (a : Fin k) (b : Fin m) (hb : b ≠ f a) (x : Fin m → ℝ) :
    reconstruct (trial s e f a b) x b =
      relu (tiltedSecond s e (relu (x (f a) + e * x b))) := by
  simp only [reconstruct, trial, hb, ite_false, ite_eq_left, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ]
  change relu (_ * hidden (trial s e f a b) x a + _) = _
  rw [trial_hidden, ite_eq_left rfl]
  congr 1
  unfold tiltedSecond
  ring

private theorem trial_stored {m k : ℕ} (s e : ℝ) (f : Fin k ↪ Fin m)
    (a : Fin k) (b : Fin m) (j : Fin k) (hj : j ≠ a) (hb : b ∉ Set.range f)
    (x : Fin m → ℝ) (hx : 0 ≤ x (f j)) :
    reconstruct (trial s e f a b) x (f j) = x (f j) := by
  have hfa : f j ≠ f a := fun heq => hj (f.injective heq)
  have hfb : f j ≠ b := fun heq => hb ⟨j, heq⟩
  unfold reconstruct
  simp only [trial, hfa, hfb, ite_false, Finset.mem_filter, Finset.mem_univ, true_and,
    f.injective.eq_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Set.mem_range_self, ite_eq_left, add_zero]
  change relu (hidden (trial s e f a b) x j) = _
  rw [trial_hidden, ite_eq_right hj, add_zero]
  simp [relu, max_eq_right hx]

private theorem trial_missing {m k : ℕ} (s e : ℝ) (hs' : s ≤ 1) (f : Fin k ↪ Fin m)
    (a : Fin k) (b i : Fin m) (hib : i ≠ b) (hi : i ∉ Set.range f) (x : Fin m → ℝ) :
    reconstruct (trial s e f a b) x i = (1 - s) / 2 := by
  have hf (j : Fin k) : f j ≠ i := fun h => hi ⟨j, h⟩
  have hfa : i ≠ f a := (hf a).symm
  have hm : 0 ≤ (1 - s) / 2 := by linarith
  simp [reconstruct, trial, hfa, hib, hf, relu, max_eq_right hm]

private theorem trial_admissible {m k : ℕ} (s e δ : ℝ) (f : Fin k ↪ Fin m)
    (a : Fin k) (b : Fin m) (hb : b ∉ Set.range f) (hδ : 0 ≤ δ)
    (he : 1 - δ ≤ 1 / (1 + e ^ 2)) :
    Admissible δ (trial s e f a b) := by
  have hba : b ≠ f a := fun h => hb ⟨a, h.symm⟩
  have hsum (j : Fin k) :
      (∑ l, (trial s e f a b).encoder j l ^ 2) = if j = a then 1 + e ^ 2 else 1 := by
    by_cases hj : j = a
    · subst j
      rw [ite_eq_left rfl, ← Finset.sum_erase_add _ _ (Finset.mem_univ (f a))]
      have hbmem : b ∈ Finset.univ.erase (f a) := Finset.mem_erase.mpr ⟨hba, Finset.mem_univ _⟩
      rw [Finset.sum_eq_single_of_mem b hbmem]
      · simp [trial, hba, hba.symm]
        ring
      · intro l hl hne
        have hlf := (Finset.mem_erase.mp hl).1
        simp [trial, hlf, hne]
    · simp [trial, hj, apply_ite (fun x : ℝ => x ^ 2)]
  intro j
  refine Or.inr ⟨f j, ?_⟩
  have hfj : f j ≠ b := fun h => hb ⟨j, h⟩
  rw [hsum]
  have hweight : (trial s e f a b).encoder j (f j) = 1 := by simp [trial, hfj]
  rw [hweight, one_pow]
  split_ifs
  · exact (le_div_iff₀ (by positivity : 0 < 1 + e ^ 2)).1 he
  · linarith

private theorem loss_trial {n k : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (e : ℝ)
    (f : Fin k ↪ Fin (n + 1)) (a : Fin k) (b : Fin (n + 1)) (hb : b ∉ Set.range f) :
    populationLoss s (trial s e f a b) =
      pairExpectation s (tiltedLoss s e) + ((n + 1 - k - 1 : ℕ) : ℝ) * variance s := by
  classical
  let p := trial s e f a b
  let used := Finset.univ.image f
  let missing := (Finset.univ \ used).erase b
  let coords := (Finset.univ.erase (f a)).erase b
  have hba : b ≠ f a := fun h => hb ⟨a, h.symm⟩
  have hused (i : Fin (n + 1)) : i ∈ used ↔ i ∈ Set.range f := by
    simp [used, Set.mem_range]
  have hbmem : b ∈ Finset.univ \ used :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hb ((hused b).1 h)⟩
  have hcount : missing.card = n + 1 - k - 1 := by
    rw [Finset.card_erase_of_mem hbmem, Finset.card_sdiff_of_subset (Finset.subset_univ used)]
    simp [used, Finset.card_image_of_injective _ f.injective]
  have hsub : missing ⊆ coords := by
    intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hib, hrem⟩
    have hif : i ≠ f a := fun h => (Finset.mem_sdiff.mp hrem).2 ((hused i).2 ⟨a, h.symm⟩)
    exact Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hif, Finset.mem_univ _⟩⟩
  have hnegl : ∀ᵐ x ∂inputLaw (n + 1) s,
      (∑ i, squaredError p x i) =
        tiltedLoss s e (x (f a)) (x b) + ∑ i ∈ missing, (x i - (1 - s) / 2) ^ 2 := by
    filter_upwards [inputLaw_ae_unit (n + 1) hs hs'] with x hx
    have hzero (i : Fin (n + 1)) (hi : i ∈ coords) (hin : i ∉ missing) :
        squaredError p x i = 0 := by
      rcases Finset.mem_erase.mp hi with ⟨hib, hi⟩
      have hif := (Finset.mem_erase.mp hi).1
      have hir : i ∈ Set.range f := by
        by_contra hm
        exact hin (Finset.mem_erase.mpr ⟨hib, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun h => hm ((hused i).1 h)⟩⟩)
      obtain ⟨j, rfl⟩ := hir
      have hj : j ≠ a := fun h => hif (congrArg f h)
      simp [squaredError, p, trial_stored s e f a b j hj hb x (hx.1 (f j))]
    have hsums : (∑ i ∈ coords, squaredError p x i) =
        ∑ i ∈ missing, (x i - (1 - s) / 2) ^ 2 := by
      rw [← Finset.sum_subset hsub (fun i hi hm => hzero i hi hm)]
      apply Finset.sum_congr rfl
      intro i hi
      rcases Finset.mem_erase.mp hi with ⟨hib, hirem⟩
      have hir : i ∉ Set.range f :=
        fun h => (Finset.mem_sdiff.mp hirem).2 ((hused i).2 h)
      simp [squaredError, p, trial_missing s e hs' f a b i hib hir x]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (f a)),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩), hsums]
    simp only [squaredError, p, trial_first, trial_second s e f a b hba, tiltedLoss]
    ring
  have hc : Continuous (Function.uncurry (tiltedLoss s e)) := by
    unfold Function.uncurry tiltedLoss tiltedFirst tiltedSecond relu
    fun_prop
  have hcoord (i : Fin (n + 1)) :
      (∫ x, (x i - (1 - s) / 2)^2 ∂inputLaw (n + 1) s) = variance s := by
    rw [marginal_integral hs hs' i (f := fun x => (x - (1 - s) / 2)^2) (by fun_prop),
      integral_constant_prediction hs hs']
    ring
  have hct : Continuous (fun x : Fin (n + 1) → ℝ => tiltedLoss s e (x (f a)) (x b)) :=
    show Continuous (Function.uncurry (tiltedLoss s e) ∘ fun x : Fin (n + 1) → ℝ => (x (f a), x b)) from
      hc.comp ((continuous_apply (f a)).prodMk (continuous_apply b))
  unfold populationLoss
  rw [integral_congr_ae hnegl,
    integral_add (input_integrable hs hs' hct)
      (input_integrable hs hs' (by fun_prop)),
    integral_pair_eval hs hs' (f a) b hba.symm hc,
    integral_pair_mixture hs hs' hc,
    integral_finsetSum _ (fun i _ => input_integrable hs hs' (by fun_prop))]
  simp [hcoord, hcount]

private theorem pair_zero_tilt {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    pairExpectation s (tiltedLoss s 0) = variance s := by
  let := coordinateLaw_probability hs hs'
  have hc : Continuous (Function.uncurry (tiltedLoss s 0)) := by
    unfold Function.uncurry tiltedLoss tiltedFirst tiltedSecond relu
    fun_prop
  rw [← integral_pair_mixture hs hs' hc]
  have heval (y : ℝ) : (∫ x, tiltedLoss s 0 x y ∂coordinateLaw s) = (y - (1 - s) / 2)^2 := by
    calc
      _ = ∫ _ : ℝ, (y - (1 - s) / 2)^2 ∂coordinateLaw s := by
        apply integral_congr_ae
        filter_upwards [coordinateLaw_ae_unit s] with x hx
        have hmean : 0 ≤ (1 - s) / 2 := by linarith
        have hfirst : tiltedFirst s 0 x = x := by unfold tiltedFirst; ring
        simp [tiltedLoss, tiltedSecond, hfirst, relu, max_eq_right hx.1,
          max_eq_right hmean]
      _ = _ := by simp
  simp_rw [heval]
  rw [integral_constant_prediction hs hs']
  ring

/-- Every positive bottleneck width admits the trial: tilt the first hidden
row and one unused output, leaving all the other stored coordinates exact. -/
theorem tilted_trial_exists {m k : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hk : 0 < k) (hkm : k < m) (e δ : ℝ) (hδ : 0 ≤ δ)
    (heδ : 1 - δ ≤ 1 / (1 + e ^ 2)) :
    ∃ p : Parameters m k, Admissible δ p ∧
      populationLoss s p =
        pairExpectation s (tiltedLoss s e) + ((m - k - 1 : ℕ) : ℝ) * variance s := by
  cases m with
  | zero => omega
  | succ n =>
    let f := Fin.castLEEmb hkm.le
    let a : Fin k := ⟨0, hk⟩
    let b : Fin (n + 1) := ⟨k, hkm⟩
    have hb : b ∉ Set.range f := by
      rintro ⟨j, hj⟩
      have hval : (j : ℕ) = k := congrArg Fin.val hj
      exact (Nat.ne_of_lt j.isLt) hval
    exact ⟨trial s e f a b, trial_admissible s e δ f a b hb hδ heδ,
      loss_trial hs hs' e f a b hb⟩

private theorem baseline_count {m k : ℕ} (hkm : k < m) :
    (1 : ℝ) + ((m - k - 1 : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) := by
  have h : 1 + (m - k - 1) = m - k := by omega
  exact_mod_cast h

/-- The fully aligned population infimum is attained at the projection
onto k features with mean predictions on the omitted features. -/
theorem frontier_zero {m k : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hk : 0 < k) (hkm : k < m) :
    frontier m k s 0 = ((m - k : ℕ) : ℝ) * variance s := by
  obtain ⟨p, hp, hL⟩ := tilted_trial_exists hs hs' hk hkm 0 0 le_rfl (by norm_num)
  have hbase := congrArg (fun x : ℝ => x * variance s) (baseline_count hkm)
  simp only [add_mul, one_mul] at hbase
  rw [pair_zero_tilt hs hs', hbase] at hL
  unfold frontier
  refine le_antisymm (csInf_le (frontier_bddBelow m k s 0) ⟨p, hp, hL⟩) ?_
  refine le_csInf ?_ ?_
  · exact ⟨populationLoss s p, p, hp, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact aligned_loss_lower hs hs' hq

/-- Quantitative upper bound from the literal tilted ReLU network. -/
theorem frontier_tilt_bound {m k : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hk : 0 < k) (hkm : k < m) {e δ : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hδ : 0 ≤ δ) (heδ : 1 - δ ≤ 1 / (1 + e ^ 2)) :
    frontier m k s δ ≤ ((m - k : ℕ) : ℝ) * variance s -
      s ^ 2 * (tiltedFirst s e 0) ^ 2 := by
  obtain ⟨p, hp, hL⟩ := tilted_trial_exists hs hs' hk hkm e δ hδ heδ
  have hinf := csInf_le (frontier_bddBelow m k s δ) ⟨p, hp, hL⟩
  have hpair := tilted_pair_bound s e hs hs' he he'
  have hbase := congrArg (fun x : ℝ => x * variance s) (baseline_count hkm)
  simp only [add_mul, one_mul] at hbase
  dsimp only [frontier]
  linarith


/-- The bound at the tilt's own impurity budget, with the atom's gain explicit. -/
theorem frontier_tilt_exact_budget {m k : ℕ} {s e : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hk : 0 < k) (hkm : k < m) (he : 0 ≤ e) (he' : e ≤ 1) :
    frontier m k s (e ^ 2 / (1 + e ^ 2)) ≤ ((m - k : ℕ) : ℝ) * variance s -
      s ^ 2 * ((1 - s) / 2) ^ 2 * e ^ 2 * (1 - e) ^ 2 / (1 + e ^ 2) ^ 2 := by
  have hr : 1 + e ^ 2 ≠ 0 := by positivity
  have heδ : 1 - e ^ 2 / (1 + e ^ 2) ≤ 1 / (1 + e ^ 2) := by
    apply le_of_eq
    field_simp
    ring
  have hb := frontier_tilt_bound hs hs' hk hkm he he' (by positivity) heδ
  rw [tilted_first_zero, div_pow, neg_sq] at hb
  convert hb using 1
  ring

/-- Every positive alignment budget beats the fully aligned infimum, including
for a bottleneck of width one. -/
theorem frontier_strict {m k : ℕ} {s δ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hk : 0 < k) (hkm : k < m) (hδ : 0 < δ) :
    frontier m k s δ < frontier m k s 0 := by
  obtain ⟨e, _, _, heδ, hpair⟩ := tilted_pair_witness s δ hs hs' hδ
  obtain ⟨p, hp, hL⟩ := tilted_trial_exists hs.le hs'.le hk hkm e δ hδ.le heδ
  have hinf := csInf_le (frontier_bddBelow m k s δ) ⟨p, hp, hL⟩
  rw [frontier_zero hs.le hs'.le hk hkm]
  have hbase := congrArg (fun x : ℝ => x * variance s) (baseline_count hkm)
  simp only [add_mul, one_mul] at hbase
  dsimp only [frontier]
  linarith

/-- The impurity threshold, with value one if the improvement set is empty. -/
def impurityThreshold (m k : ℕ) (s : ℝ) : ℝ := by
  classical
  let improves := {δ : ℝ | δ ∈ Icc 0 1 ∧ frontier m k s δ < frontier m k s 0}
  exact if improves.Nonempty then sInf improves else 1

/-- MAIS O48(1) for every positive bottleneck width and every interior sparsity. -/
theorem o48_part1 {m k : ℕ} {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hk : 0 < k) (hkm : k < m) : impurityThreshold m k s = 0 := by
  have hset :
      {δ : ℝ | δ ∈ Icc 0 1 ∧ frontier m k s δ < frontier m k s 0} = Ioc 0 1 := by
    ext δ
    constructor
    · rintro ⟨hδ, hlt⟩
      refine ⟨lt_of_le_of_ne hδ.1 ?_, hδ.2⟩
      intro heq
      subst δ
      exact (lt_irrefl _) hlt
    · intro hδ
      exact ⟨⟨hδ.1.le, hδ.2⟩, frontier_strict hs hs' hk hkm hδ.1⟩
  dsimp only [impurityThreshold]
  rw [hset, ite_eq_left ⟨1, zero_lt_one, le_rfl⟩, csInf_Ioc zero_lt_one]


/-- With zero hidden units, relaxing the alignment budget has no effect. -/
theorem impurityThreshold_zero_width (m : ℕ) (s : ℝ) :
    impurityThreshold m 0 s = 1 := by
  have heq (δ : ℝ) : frontier m 0 s δ = frontier m 0 s 0 := by
    unfold frontier
    congr 1
    ext x
    simp [Admissible]
  simp [impurityThreshold, heq]

#print axioms admissible_iff_monosemanticity
#print axioms aligned_loss_lower
#print axioms tilted_trial_exists
#print axioms frontier_zero
#print axioms frontier_eq_index_inf
#print axioms frontier_tilt_bound
#print axioms frontier_tilt_exact_budget
#print axioms frontier_strict
#print axioms o48_part1
#print axioms impurityThreshold_zero_width

end

end MAIS.AlignmentFrontier
