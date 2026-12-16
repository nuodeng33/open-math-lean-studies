import MAISDecayChamber
import MAISDecayRate

/-! The strictly inactive open chamber. We prove nonescape and the predictor
identity for *all* complete flows, not just the explicit exponential solution. -/
namespace MAIS.Decay
noncomputable section
open Filter Topology Set MeasureTheory

/-- On an open smooth patch the whole Clarke hull is the ordinary differential. -/
theorem clarke_on_patch {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set W} (hU : IsOpen U) {f F : W → ℝ} (hF : ContDiff ℝ 1 F)
    (he : EqOn f F U) {x : W} (hx : x ∈ U) {p : W →L[ℝ] ℝ}
    (hp : p ∈ clarkeHull f x) : p = fderiv ℝ F x := by
  let S := {z : W × (W →L[ℝ] ℝ) | z.1 ∉ U} ∪
    {z : W × (W →L[ℝ] ℝ) | z.2 = fderiv ℝ F z.1}
  have hs : IsClosed S := (hU.isClosed_compl.preimage continuous_fst).union
    (isClosed_eq continuous_snd ((hF.continuous_fderiv le_rfl).comp continuous_fst))
  have graph : closure {z : W × (W →L[ℝ] ℝ) | HasFDerivAt f z.2 z.1} ⊆ S := by
    apply closure_minimal _ hs
    intro z hz
    by_cases hy : z.1 ∈ U
    · right
      change HasFDerivAt f z.2 z.1 at hz
      exact hz.unique (((hF.differentiable le_rfl) z.1).hasFDerivAt.congr_of_eventuallyEq
        ((hU.eventually_mem hy).mono fun _ hu => he hu))
    · exact Or.inl hy
  have hh : clarkeHull f x ⊆ {fderiv ℝ F x} := by
    apply closure_minimal _ isClosed_singleton
    apply convexHull_min _ (convex_singleton _)
    intro q hq
    exact (graph (show (x,q) ∈ _ from hq)).resolve_left (fun hn => hn hx)
  exact hh hp

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]

def inactive (ι G : Type*) : Set (Weights ι G) :=
  {x | ∀ i a b, x.1 i a + x.2.1 i b < 0}

omit [Group G] in
theorem inactive_open : IsOpen (inactive ι G) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  change ∀ᶠ y in 𝓝 x, ∀ i a b, y.1 i a + y.2.1 i b < 0
  refine eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
  have hc : Continuous (fun y : Weights ι G => y.1 i a + y.2.1 i b) := by fun_prop
  exact hc.continuousAt.eventually (gt_mem_nhds (hx i a b))

omit [Group G] [Fintype G] [Fintype ι] in
theorem inactive_nonempty : (inactive ι G).Nonempty := by
  refine ⟨(fun _ _ => -1, fun _ _ => -1, fun _ _ => 0), fun i a b => ?_⟩
  norm_num

omit [Group G] [Fintype G] [Fintype ι] in
theorem inactive_scale {x : Weights ι G} (hx : x ∈ inactive ι G) {r : ℝ} (hr : 0 < r) :
    r • x ∈ inactive ι G := by
  intro i a b
  change r * x.1 i a + r * x.2.1 i b < 0
  rw [← mul_add]
  exact mul_neg_of_pos_of_neg hr (hx i a b)

omit [Group G] [Fintype G] in
theorem inactive_logits {x : Weights ι G} (hx : x ∈ inactive ι G) (a b c : G) :
    networkLogits x.1 x.2.1 x.2.2 a b c = 0 := by
  unfold networkLogits
  exact Finset.sum_eq_zero fun i _ => by rw [max_eq_left (hx i a b).le, mul_zero]

private theorem inactive_agree (r : ℝ) :
    EqOn (energy r) (maskedEnergy (0 : Gate ι G) r) (inactive ι G) := by
  intro y hy
  have he : networkLogits y.1 y.2.1 y.2.2 = maskedLogit (0 : Gate ι G) y := by
    funext a b c
    rw [inactive_logits hy]
    simp [maskedLogit]
  unfold energy decayObjective networkCrossEntropy
  rw [he]
  rfl

theorem inactive_action {x : Weights ι G} (hx : x ∈ inactive ι G) {r : ℝ}
    {p : Weights ι G →L[ℝ] ℝ} (hp : p ∈ clarkeHull (energy r) x) (y : Weights ι G) :
    p y = 2*r * parameterPair x y := by
  rw [clarke_on_patch inactive_open (masked_smooth _ r) (inactive_agree r) hx hp,
    masked_deriv]
  simp [tableMean, rowDelta, logitsDelta]

private theorem IntegralCurve.add {a b c d : ℝ → ℝ} (ha : IntegralCurve a b)
    (hc : IntegralCurve c d) : IntegralCurve (fun t => a t+c t) (fun t => b t+d t) := by
  refine ⟨ha.cont.add hc.cont, fun t h => (ha.int t h).add (hc.int t h), ?_⟩
  intro s t hs hst
  have hsub : Ioc s t ⊆ Icc 0 t := fun _ h => ⟨hs.trans h.1.le,h.2⟩
  rw [integral_add ((ha.int t (hs.trans hst)).mono_set hsub)
    ((hc.int t (hs.trans hst)).mono_set hsub), ← ha.inc _ _ hs hst, ← hc.inc _ _ hs hst]
  ring

private theorem IntegralCurve.mul_const {a b : ℝ → ℝ} (ha : IntegralCurve a b)
    (r : ℝ) : IntegralCurve (fun t => a t*r) (fun t => b t*r) := by
  refine ⟨ha.cont.mul continuousOn_const, fun t h => (ha.int t h).mul_const r, ?_⟩
  intro s t hs hst
  rw [integral_mul_const, ← ha.inc _ _ hs hst, sub_mul]

private theorem IntegralCurve.sum {J : Type*} [Fintype J] {a b : J → ℝ → ℝ}
    (h : ∀ i, IntegralCurve (a i) (b i)) :
    IntegralCurve (fun t => ∑ i, a i t) (fun t => ∑ i, b i t) := by
  refine ⟨continuousOn_finset_sum _ (fun i _ => (h i).cont),
    fun t ht => integrable_finset_sum _ (fun i _ => (h i).int t ht), ?_⟩
  intro s t hs hst
  have hsub : Ioc s t ⊆ Icc 0 t := fun _ h => ⟨hs.trans h.1.le,h.2⟩
  rw [integral_finset_sum _ (fun i _ => ((h i).int t (hs.trans hst)).mono_set hsub),
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (h i).inc s t hs hst

variable {r : ℝ} {x v : ℝ → Weights ι G}

theorem IsClarkeFlow.pair (h : IsClarkeFlow r x v) (y : Weights ι G) :
    IntegralCurve (fun t => parameterPair (x t) y) (fun t => parameterPair (v t) y) :=
  IntegralCurve.sum (fun i => ((IntegralCurve.sum fun a =>
      (h.u i a).mul_const (y.1 i a)).add
    (IntegralCurve.sum fun a => (h.w i a).mul_const (y.2.1 i a))).add
    (IntegralCurve.sum fun a => (h.z i a).mul_const (y.2.2 i a)))

omit [Group G] in
theorem parameterPair_smul (s : ℝ) (x y : Weights ι G) :
    parameterPair (s • x) y = s * parameterPair x y := by
  simp only [parameterPair, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum, ← mul_add]

omit [Group G] in
theorem parameterPair_ext {x z : Weights ι G} (h : ∀ y, parameterPair x y = parameterPair z y) :
    x = z := by
  have hs : parameterPair (x-z) (x-z) = parameterPair x (x-z) - parameterPair z (x-z) := by
    simp only [parameterPair, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [h, sub_self, parameterPair_self] at hs
  have hn : (x-z).1 = 0 ∧ (x-z).2.1 = 0 ∧ (x-z).2.2 = 0 := by
    by_contra! hu
    exact (networkSqNorm_pos_of_weights_ne_zero _ _ _ (by tauto :
      (x-z).1 ≠ 0 ∨ (x-z).2.1 ≠ 0 ∨ (x-z).2.2 ≠ 0)).ne' hs
  exact sub_eq_zero.mp (Prod.ext hn.1 (Prod.ext hn.2.1 hn.2.2))

private theorem inactive_before (h : IsClarkeFlow r x v) {T : ℝ} (hT : 0 ≤ T)
    (hx : ∀ s ∈ Ioo 0 T, x s ∈ inactive ι G) : x T = Real.exp (-2*r*T) • x 0 := by
  rcases hT.eq_or_lt with rfl | hT
  · simp
  apply parameterPair_ext
  intro y
  rw [parameterPair_smul]
  have H := h.pair y
  let φ := fun t => parameterPair (x t) y
  let ψ := fun t => -2*r*φ t
  have hc : ContinuousOn ψ (Ici 0) := continuousOn_const.mul H.cont
  have hinc (t) (ht : t ∈ Icc 0 T) : φ t = (∫ s in (0:ℝ)..t, ψ s) + φ 0 := by
    rw [intervalIntegral.integral_of_le ht.1, ← sub_eq_iff_eq_add]
    dsimp [φ]
    rw [H.inc 0 t le_rfl ht.1]
    apply integral_congr_ae
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hall := ae_mono (Measure.restrict_mono_set (μ:=volume)
      (show Ioo 0 t ⊆ Ici 0 from fun _ h' => h'.1.le)) h.inclusion
    filter_upwards [hall,ae_restrict_mem measurableSet_Ioo] with s hs hs'
    obtain ⟨p,hp,he⟩ := hs
    have hi := inactive_action (hx s ⟨hs'.1,hs'.2.trans_le ht.2⟩) hp y
    rw [he] at hi
    dsimp [ψ,φ]
    linarith
  have hd (t) (ht : t ∈ Ioo 0 T) : HasDerivAt φ (ψ t) t := by
    have hi : IntervalIntegrable ψ volume 0 t :=
      ContinuousOn.intervalIntegrable (hc.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Ici_self))
    have he := intervalIntegral.integral_hasDerivAt_right hi
      ((hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht.1)
      (hc.continuousAt (Ici_mem_nhds ht.1))
    apply (he.add_const (φ 0)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact hinc s hs
  let F := fun t => φ t * Real.exp (2*r*t)
  have hc' : ContinuousOn F (Icc 0 T) :=
    (H.cont.mono Icc_subset_Ici_self).mul (by fun_prop)
  have hd' (t) (ht : t ∈ Ioo 0 T) : HasDerivAt F 0 t := by
    convert (hd t ht).mul (((hasDerivAt_id' t).const_mul (2*r)).exp) using 1
    dsimp [ψ]; ring
  obtain ⟨s,_,he⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) hT hc' hd'
  have he' : φ T * Real.exp (2*r*T) = φ 0 := by
    have h0 := (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hT.ne')
    simpa [F] using sub_eq_zero.mp h0
  change φ T = Real.exp _ * φ 0
  rw [neg_mul, neg_mul, Real.exp_neg, mul_comm, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
  exact he'

/-- Every complete Clarke flow in this open chamber is exactly the decay ray. -/
theorem IsClarkeFlow.inactive_rigidity (h : IsClarkeFlow r x v) (h0 : x 0 ∈ inactive ι G)
    (t : ℝ) (ht : 0 ≤ t) : x t = Real.exp (-2*r*t) • x 0 := by
  let F := fun s => x (max 0 s)
  have hc : Continuous F := h.cont.comp_continuous (continuous_const.max continuous_id)
    (fun s => show (0:ℝ) ≤ max 0 s from le_max_left _ _)
  have he (s : ℝ) (hs : 0 ≤ s) : F s = x s := by simp [F, max_eq_right hs]
  let K := Icc 0 t ∩ F ⁻¹' (inactive ι G)ᶜ
  have hk : IsCompact K := isCompact_Icc.inter_right (inactive_open.isClosed_compl.preimage hc)
  have ha : ∀ s ∈ Icc 0 t, x s ∈ inactive ι G := by
    intro s hs
    by_contra hn
    have hne : K.Nonempty := ⟨s,hs, show F s ∉ inactive ι G by rwa [he s hs.1]⟩
    obtain ⟨b,hb,hm⟩ := hk.exists_isMinOn hne continuous_id.continuousOn
    have hbefore : ∀ z ∈ Ioo 0 b, x z ∈ inactive ι G := by
      intro z hz
      by_contra hnz
      have hz' : z ∈ K := ⟨⟨hz.1.le,hz.2.le.trans hb.1.2⟩,
        show F z ∉ inactive ι G by rwa [he z hz.1.le]⟩
      exact (not_le.mpr hz.2) (hm hz')
    apply hb.2
    rw [he b hb.1.1, inactive_before h hb.1.1 hbefore]
    exact inactive_scale h0 (Real.exp_pos _)
  exact inactive_before h ht (fun s hs => ha s ⟨hs.1.le,hs.2.le⟩)

open private MAIS.Decay.integral_of_derivative from MAISDecayRate

theorem inactive_exists {z : Weights ι G} (hz : z ∈ inactive ι G) (r : ℝ) :
    ∃ x v, IsClarkeFlow r x v ∧ x 0 = z := by
  let f := fun t : ℝ => Real.exp (-2*r*t)
  let g := fun t : ℝ => -2*r*f t
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    convert ((hasDerivAt_id' t).const_mul (-2*r)).exp using 1
    dsimp [g,f]; ring
  have hi (a : ℝ) : IntegralCurve (fun t => f t * a) (fun t => g t * a) :=
    MAIS.Decay.integral_of_derivative (fun t _ => (hd t).mul_const a)
      (by unfold g f; fun_prop)
  refine ⟨fun t => f t • z,fun t => g t • z, ?_, by simp [f]⟩
  refine ⟨fun i a => hi (z.1 i a),fun i a => hi (z.2.1 i a),fun i a => hi (z.2.2 i a), ?_⟩
  filter_upwards with t
  have hx : f t • z ∈ inactive ι G := inactive_scale hz (Real.exp_pos _)
  have hp := masked_in_clarke (0 : Gate ι G) r (f t • z)
    (subset_closure (show StrictMask (0 : Gate ι G) (f t • z)
    from fun i a b => Or.inr ⟨rfl,hx i a b⟩))
  refine ⟨_,hp,fun y => ?_⟩
  rw [inactive_action hx hp,parameterPair_smul,parameterPair_smul]
  unfold g
  ring

def predictor (z : Weights ι G) (a b c : G) : ℝ :=
  Real.exp (networkLogits z.1 z.2.1 z.2.2 a b c) /
    ∑ d, Real.exp (networkLogits z.1 z.2.1 z.2.2 a b d)

omit [Group G] in
theorem inactive_predictor {z : Weights ι G} (hz : z ∈ inactive ι G) (a b c : G) :
    predictor z a b c = (Fintype.card G : ℝ)⁻¹ := by
  simp [predictor,inactive_logits hz]

theorem IsClarkeFlow.uniform_prediction [Nontrivial G] [Nonempty ι] (h : IsClarkeFlow r x v) (hr : decayThreshold G ≤ r)
    (a b c : G) : Tendsto (fun t => predictor (x t) a b c) atTop (𝓝 (Fintype.card G : ℝ)⁻¹) := by
  have hf : Continuous (fun z : Weights ι G => predictor z a b c) := by
    unfold predictor
    apply Continuous.div
    · unfold networkLogits; fun_prop
    · unfold networkLogits; fun_prop
    intro z
    exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  have hz : predictor (0 : Weights ι G) a b c = (Fintype.card G : ℝ)⁻¹ := by
    simp [predictor, networkLogits]
  rw [← hz]
  exact hf.continuousAt.tendsto.comp (h.tendsto_zero hr)


/-- Output-centered logit table. -/
def centered (z : Weights ι G) (a b c : G) := center (networkLogits z.1 z.2.1 z.2.2 a b) c

/-- Probability-normalized tensor L² norm. -/
def tensorNorm (z : Weights ι G) :=
  Real.sqrt (tableMean fun a b => mean fun c => centered z a b c ^ 2)

/-- Correlation with the pullback of any complex character. Division by zero
returns zero in Lean, also matching the specified convention at the zero tensor. -/
def characterBeta (z : Weights ι G) (χ : G → ℂ) : ℂ :=
  (∑ a, ∑ b, ∑ c, (centered z a b c : ℂ) * star (χ (a*b*c⁻¹))) /
    ((Fintype.card G : ℂ)^3 * (tensorNorm z : ℂ))

/-- Input classes are finite sets of characters, e.g., {χ,conj χ}. The
theorem below holds for *every* choice of classes, so does not require
orthogonality, classification or any representation assumptions. -/
def keySet (classes : Set (Finset (G → ℂ))) (ε : ℝ) (z : Weights ι G) :=
  {C ∈ classes | ε ≤ Real.sqrt (∑ χ ∈ C, ‖characterBeta z χ‖ ^ 2)}

theorem inactive_keySet {z : Weights ι G} (hz : z ∈ inactive ι G)
    (classes : Set (Finset (G → ℂ))) {ε : ℝ} (hε : 0 < ε) :
    keySet classes ε z = ∅ := by
  ext C
  simp [keySet, characterBeta, centered, center, mean, inactive_logits hz, not_le.mpr hε]

theorem empty_chamber [Nontrivial G] [Nonempty ι] (hr : decayThreshold G ≤ r)
    (classes : Set (Finset (G → ℂ))) {ε : ℝ} (hε : 0 < ε) :
    IsOpen (inactive ι G) ∧ (inactive ι G).Nonempty ∧
    ∀ z ∈ inactive ι G, (∃ x v, IsClarkeFlow r x v ∧ x 0 = z) ∧
      ∀ x v, IsClarkeFlow r x v → x 0 = z →
        (∀ t : ℝ, 0 ≤ t → keySet classes ε (x t) = ∅ ∧
          ∀ a b c, predictor (x t) a b c = (Fintype.card G : ℝ)⁻¹) ∧
        ∀ a b c, Tendsto (fun t => predictor (x t) a b c) atTop (𝓝 (Fintype.card G : ℝ)⁻¹) := by
  refine ⟨inactive_open,inactive_nonempty,fun z hz => ⟨inactive_exists hz r, ?_⟩⟩
  intro x v h he
  subst z
  refine ⟨fun t ht => ?_, h.uniform_prediction hr⟩
  have hx : x t ∈ inactive ι G := by
    rw [h.inactive_rigidity hz t ht]
    exact inactive_scale hz (Real.exp_pos _)
  exact ⟨inactive_keySet hx classes hε, inactive_predictor hx⟩

omit [Group G] in
theorem inactive_positive [MeasurableSpace (Weights ι G)] (μ : Measure (Weights ι G))
    [μ.IsOpenPosMeasure] : 0 < μ (inactive ι G) :=
  inactive_open.measure_pos μ inactive_nonempty

#print axioms inactive_positive
#print axioms IsClarkeFlow.inactive_rigidity
#print axioms inactive_exists
#print axioms IsClarkeFlow.uniform_prediction
#print axioms empty_chamber
end
end MAIS.Decay
