module

public import Activity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal
namespace Dictionary

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev RawNoise (n : ℕ) := Fin n → ℝ

def iid (n : ℕ) (v : ℝ≥0) := Measure.pi fun _ : Fin n => gaussianReal 0 v

instance (n : ℕ) (v : ℝ≥0) : IsProbabilityMeasure (iid n v) := by unfold iid; infer_instance

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ}

theorem iid_dominates (n : ℕ) (hv : v ≠ 0) : (volume : Measure (RawNoise n)) ≪ iid n v := by
  induction n with
  | zero =>
    unfold iid RawNoise
    rw [Measure.pi_of_empty, Measure.volume_pi_eq_dirac]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have h1 : MeasurePreserving e (iid (n+1) v) ((gaussianReal 0 v).prod (iid n v)) :=
      measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 v) 0
    have h2 : MeasurePreserving e volume ((volume : Measure ℝ).prod (volume : Measure (RawNoise n))) :=
      volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    have h := e.symm.measurableEmbedding.absolutelyContinuous_map
      ((gaussianReal_absolutelyContinuous' 0 hv).prod ih)
    rw [(MeasurePreserving.symm e h1).map_eq, (MeasurePreserving.symm e h2).map_eq] at h
    exact h

def noisy (μ : Measure (Ambient n)) (v : ℝ≥0) :=
  (μ.prod (iid n v)).map (fun p => p.1 + WithLp.toLp ((2 : ℕ) : ENNReal) p.2)

/-- An arbitrary independent signal convolved with nondegenerate, centered
    i.i.d. Gaussian noise dominates Lebesgue measure, regardless of signal atoms. -/
theorem noisy_dominates (μ : Measure (Ambient n)) [IsProbabilityMeasure μ] (hv : v ≠ 0) :
    (volume : Measure (Ambient n)) ≪ noisy μ v := by
  intro S hS
  have h : ∀ᵐ y ∂noisy μ v, y ∉ S := ae_iff.mpr (by simpa using hS)
  have hc : Continuous (fun p : Ambient n × RawNoise n => p.1 + WithLp.toLp 2 p.2) :=
    continuous_fst.add ((PiLp.continuous_toLp 2 _).comp continuous_snd)
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod
    (ae_of_ae_map hc.measurable.aemeasurable (μ := μ.prod (iid n v)) h)).exists
  have hx' : ∀ᵐ z ∂(volume : Measure (RawNoise n)), x + WithLp.toLp 2 z ∉ S :=
    hx.filter_mono (iid_dominates n hv).ae_le
  have ht := (measurePreserving_add_left (volume : Measure (Ambient n)) x).comp
    (PiLp.volume_preserving_toLp (Fin n))
  have hm : (volume : Measure (RawNoise n)) ((fun z => x + WithLp.toLp 2 z) ⁻¹' S) = 0 := by
    simpa [preimage] using ae_iff.mp hx'
  have hm' : MeasurableEmbedding ((fun y : Ambient n => x + y) ∘ (WithLp.toLp 2 : RawNoise n → Ambient n)) :=
    (Homeomorph.addLeft x).measurableEmbedding.comp (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm.measurableEmbedding
  rw [← ht.map_eq, hm'.map_apply]
  exact hm

theorem diffuse_above (hn : 2 ≤ n) (hl : 0 < lam) {μ : Measure (Ambient n)}
    (hd : (volume : Measure (Ambient n)) ≪ μ) (m : ℕ) : ¬ FitsBudget lam μ m := by
  rintro ⟨A,ha,_⟩
  have h (u : Dir (Ambient n)) : ∀ᵐ y ∂(volume : Measure (Ambient n)), y ∉ ray lam u := by
    let W := Submodule.span ℝ {(u : Ambient n)}
    have hu : (u : Ambient n) ≠ 0 := norm_ne_zero_iff.mp (by simp)
    have hw : W ≠ ⊤ := by
      intro e
      have hf : Module.finrank ℝ W = 1 := finrank_span_singleton hu
      rw [e, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at hf
      omega
    have hp := Measure.addHaar_submodule volume W hw
    have hm : volume (ray lam u) = 0 := by
      refine measure_mono_null (fun y ⟨hy,he⟩ => ?_) hp
      have he' : ‖y‖ • (u : Ambient n) = y := by rw [he,dir_scale (hl.trans hy)]
      exact he' ▸ W.smul_mem ‖y‖ (Submodule.subset_span (mem_singleton _))
    exact ae_iff.mpr (by simpa using hm)
  have hh : ∀ᵐ y ∂(volume : Measure (Ambient n)), ∀ u : ↥A, y ∉ ray lam u.val :=
    ae_all_iff.mpr fun u => h u.val
  have hc : 0 < volume {y : Ambient n | lam < ‖y‖} := by
    apply (isOpen_lt continuous_const continuous_norm).measure_pos (volume : Measure (Ambient n))
    refine ⟨EuclideanSpace.single (⟨0,by omega⟩ : Fin n) (lam + 1), ?_⟩
    simp [Real.norm_eq_abs, abs_of_pos (show 0 < lam + 1 by positivity)]
  obtain ⟨y,hy,h₁,h₂⟩ := ((frequently_ae_mem_iff.mpr hc.ne').and_eventually
    (hh.and (ha.1.filter_mono hd.ae_le))).exists
  obtain ⟨u,hu,he⟩ := h₂ hy
  exact h₁ ⟨u,hu⟩ ⟨hy,he⟩

theorem gaussian_activity (hn : 2 ≤ n) (hl : 0 < lam) (hv : v ≠ 0)
    {μ : Measure (Ambient n)} [IsProbabilityMeasure μ] (hm : Moment (noisy μ v))
    {U : Dict (Ambient n) m} (hu : Optimal lam (noisy μ v) U) :
    Function.Injective U ∧ ∀ j, Required lam (noisy μ v) U j :=
  (excess_activity hl hm (diffuse_above hn hl (noisy_dominates μ hv) m) hu).2

end Dictionary
