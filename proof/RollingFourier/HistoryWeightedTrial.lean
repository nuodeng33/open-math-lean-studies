module
public import RollingFourier.HistoryFiltration
public import RollingFourier.TrialProcess

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal
noncomputable section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- For a fixed supplied proposal stream, every cost determined by the
actual revealed history before candidate i is measurable in the past
coin filtration, because the history depends only on those coin
coordinates. This allows the weighted trial estimate uniformly for
every supplied proposal list. -/
theorem history_weight_predictable (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (proposal : ℕ → A) (cost : RevealedHistory A → ℝ) (i : ℕ) :
    StronglyMeasurable[(prefixFiltration : Filtration ℕ
      (inferInstance : MeasurableSpace (ℕ → Bool))) i]
      (fun coin => cost (revealHistory W allowed coin proposal i)) := by
  classical
  let f := fun q : Fin i → Bool =>
    cost (revealHistory W allowed (fun j => if hj : j < i then q ⟨j,hj⟩ else false) proposal i)
  let res := fun coin : ℕ → Bool => fun j : Fin i => coin j.val
  have hres : Measurable[(prefixFiltration : Filtration ℕ
      (inferInstance : MeasurableSpace (ℕ → Bool))) i] res := by
    refine @Measurable.of_eval (ℕ → Bool) (Fin i) (fun _ => Bool)
      ((prefixFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool))) i) _ res ?_
    intro j
    change Measurable[⨆ k < i, MeasurableSpace.comap (fun ω : ℕ → Bool => ω k) inferInstance]
      (fun coin : ℕ → Bool => coin j.val)
    exact (comap_measurable (fun ω : ℕ → Bool => ω j.val)).mono
      (le_iSup_of_le j.val (le_iSup_of_le j.isLt le_rfl)) le_rfl
  have heq : (fun coin => cost (revealHistory W allowed coin proposal i)) = f ∘ res := by
    funext coin
    dsimp [f, res, Function.comp_def]
    congr 1
    apply history_depends_only_on_revealed
    · intro j hj
      simp [hj]
    · intro j _
      rfl
  rw [heq]
  exact ((measurable_of_finite f).comp hres).stronglyMeasurable

/-- Actual weighted trial cost in the common independent coin/proposal
experiment, with before-quota activation included in the weight.
Conditioning on a fixed supplied proposal list is harmless here
because the coins are independent of that entire list; after proving
the uniform coin tail we integrate over the independent proposal
stream. -/
theorem weighted_trial_whole_experiment (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (p : PMF A) (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (cost : RevealedHistory A → ℝ) (B : ℝ≥0)
    (hcost : ∀ h, cost h ∈ Set.Icc (0:ℝ) (B:ℝ))
    (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    ((Measure.infinitePi (fun _ : ℕ => (trialPMF α hα0 hα1).toMeasure)).prod
      (Measure.infinitePi (fun _ : ℕ => p.toMeasure))).real
      {ω | δ ≤ ∑ i ∈ range N, (if (revealHistory W allowed ω.1 ω.2 i).accepted < W
          then cost (revealHistory W allowed ω.1 ω.2 i) else 0)*(coinValue (ω.1 i)-α)} ≤
      Real.exp (-δ^2/(2*(N:ℝ)*(B:ℝ)^2)) := by
  classical
  let μc := Measure.infinitePi (fun _ : ℕ => (trialPMF α hα0 hα1).toMeasure)
  let μp := Measure.infinitePi (fun _ : ℕ => p.toMeasure)
  let cost' := fun h => if h.accepted < W then cost h else 0
  let E : Set ((ℕ → Bool) × (ℕ → A)) :=
    {ω | δ ≤ ∑ i ∈ range N, cost' (revealHistory W allowed ω.1 ω.2 i)*(coinValue (ω.1 i)-α)}
  have hE : MeasurableSet E := by
    apply measurableSet_le measurable_const
    apply Finset.measurable_fun_sum
    intro i _
    have hm : Measurable[⊤] cost' := fun _ _ => trivial
    exact (hm.comp (revealHistory_measurable W allowed i)).mul
      (((measurable_of_finite coinValue).comp ((measurable_pi_apply i).comp measurable_fst)).sub_const _)
  have hbound (proposal : ℕ → A) :
      μc.real {coin | δ ≤ ∑ i ∈ range N, cost' (revealHistory W allowed coin proposal i)*
        (coinValue (coin i)-α)} ≤ Real.exp (-δ^2/(2*(N:ℝ)*(B:ℝ)^2)) := by
    apply actual_trial_weight_tail α hα0 hα1 B
      (fun i coin => cost' (revealHistory W allowed coin proposal i))
      (fun i => history_weight_predictable W allowed proposal cost' i)
    · intro i coin
      dsimp [cost']
      split
      · exact hcost _
      · exact ⟨le_rfl,B.coe_nonneg⟩
    · exact hδ
  change (μc.prod μp).real E ≤ _
  rw [measureReal_def]
  have H : μc.prod μp E ≤ ENNReal.ofReal (Real.exp (-δ^2/(2*(N:ℝ)*(B:ℝ)^2))) := by
    rw [Measure.prod_apply_symm hE]
    calc
      _ ≤ ∫⁻ _ : ℕ → A, ENNReal.ofReal (Real.exp (-δ^2/(2*(N:ℝ)*(B:ℝ)^2))) ∂μp := by
        apply lintegral_mono
        intro proposal
        have h := hbound proposal
        change (μc ((fun coin => (coin,proposal)) ⁻¹' E)).toReal ≤ _ at h
        exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μc _) (by positivity)).2 h
      _ = _ := by simp
  exact (ENNReal.toReal_mono (by simp) H).trans_eq (ENNReal.toReal_ofReal (by positivity))

end
end MultiplicationBudget.RollingFourier
