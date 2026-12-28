module
public import RollingFourier.PairProcess
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- The actual independent proposal stream is supplied in advance.
Its past filtration at i contains exactly coordinates k<i, so future
proposal i remains independent of the complete past. -/
def prefixFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → A)) where
  seq i := ⨆ j < i, MeasurableSpace.comap (fun ω : ℕ → A => ω j) inferInstance
  mono' _ _ hij := iSup₂_le fun k hk => le_iSup_of_le k (le_iSup_of_le (hk.trans_le hij) le_rfl)
  le' _ := iSup₂_le fun j _ => (measurable_pi_apply j).comap_le

omit [Fintype A] [MeasurableSingletonClass A] in
lemma coord_in_next (i : ℕ) :
    MeasurableSpace.comap (fun ω : ℕ → A => ω i) inferInstance ≤
      (prefixFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → A))) (i+1) := by
  change _ ≤ ⨆ j < i+1, MeasurableSpace.comap (fun ω : ℕ → A => ω j) inferInstance
  exact le_iSup_of_le i (le_iSup_of_le (Nat.lt_succ_self i) le_rfl)

omit [Fintype A] [MeasurableSingletonClass A] in
lemma fresh_coord_independent (p : PMF A) (i : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → A => ω i) inferInstance)
      ((prefixFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → A))) i)
      (Measure.infinitePi (fun _ : ℕ => p.toMeasure)) := by
  have hi := iIndepFun_infinitePi (P := fun _ : ℕ => p.toMeasure)
    (X := fun _ => id) (fun _ => measurable_id)
  suffices Indep (⨆ j ∈ ({i} : Set ℕ), MeasurableSpace.comap (fun ω : ℕ → A => ω j) inferInstance)
      (⨆ j ∈ Set.Iio i, MeasurableSpace.comap (fun ω : ℕ → A => ω j) inferInstance)
      (Measure.infinitePi (fun _ : ℕ => p.toMeasure)) by
    change Indep _ (⨆ j < i, MeasurableSpace.comap (fun ω : ℕ → A => ω j) inferInstance) _
    simpa only [_root_.iSup_singleton,Set.mem_Iio] using this
  exact indep_iSup_of_disjoint (fun k => (measurable_pi_apply k).comap_le) hi (by simp)

/-- The atom cap of the actual real-weighted proposal law is exactly
the cap on every coordinate value of the pre-supplied product stream. -/
lemma proposal_coord_atom (w : A → ℝ) (x : A → ℤ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1) (i : ℕ) (z : ℤ) :
    (Measure.infinitePi (fun _ : ℕ => (lawPMF w hw hm).toMeasure)).real
      {ω | x (ω i) = z} = OriginalOuter.atom w x z := by
  rw [measureReal_def]
  have h := Measure.infinitePi_map_eval (fun _ : ℕ => (lawPMF w hw hm).toMeasure) i
  have hs : MeasurableSet {a | x a = z} := (measurable_of_finite x) (MeasurableSet.singleton _)
  change ((Measure.infinitePi (fun _ : ℕ => (lawPMF w hw hm).toMeasure)) ((fun ω => ω i) ⁻¹' {a | x a = z})).toReal = _
  rw [← Measure.map_apply (measurable_pi_apply i) hs,h]
  exact law_fiber_probability w x hw hm z

/-- Actual stopped pair concentration from the original proposal law
and independent product sampling. It has no extra probabilistic
assumptions of a conditional bound, filtration or independent increments.
For each fixed z, all increments and the stopping history are explicit. -/
theorem actual_proposal_pair_tail (w : A → ℝ) (x : A → ℤ)
    (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (cap : ℝ) (hcap0 : 0 ≤ cap) (hcap : ∀ z, OriginalOuter.atom w x z ≤ cap)
    (z : ℤ) (B : ℝ≥0) (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    (Measure.infinitePi (fun _ : ℕ => (lawPMF w hw hm).toMeasure)).real
      {ω | (∑ i ∈ range N, (i:ℝ)*cap)+δ ≤
        ∑ i ∈ range N, (noExcess (fun i ω => ω i) x i B).indicator
        (fun ω => ∑ j ∈ range i, if x (ω j)+x (ω i)=z then (1:ℝ) else 0) ω} ≤
      Real.exp (-δ^2/(2*(N:ℝ)*(B:ℝ)^2)) := by
  exact stopped_pair_process_tail prefixFiltration (fun i ω => ω i) x
    (fun i => MeasurableSpace.comap (fun ω : ℕ → A => ω i) inferInstance)
    coord_in_next (fun _ => comap_measurable _) (fresh_coord_independent (lawPMF w hw hm))
    cap hcap0 (fun i a => (proposal_coord_atom w x hw hm i a).trans_le (hcap a))
    z B N δ hδ

end
end MultiplicationBudget.RollingFourier
