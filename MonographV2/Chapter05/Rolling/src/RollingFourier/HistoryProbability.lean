module
public import RollingFourier.HistoryProcess
public import RollingFourier.DeferredProposal
public import RollingFourier.TrialProcess

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
variable {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Cylinder fixing the first r coordinates of a supplied stream. -/
def streamCylinder {B : Type} (x : ℕ → B) (r : ℕ) : Set (ℕ → B) :=
  {y | ∀ j < r, y j = x j}

lemma streamCylinder_measurable {B : Type} [MeasurableSpace B] [MeasurableSingletonClass B]
    (x : ℕ → B) (r : ℕ) :
    MeasurableSet[(prefixFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → B))) r]
      (streamCylinder x r) := by
  rw [show streamCylinder x r = ⋂ j ∈ range r, {y | y j = x j} by
    ext y; simp [streamCylinder]]
  apply Finset.measurableSet_biInter
  intro j hj
  have hle : MeasurableSpace.comap (fun ω : ℕ → B => ω j) inferInstance ≤
      (prefixFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → B))) r := by
    change _ ≤ ⨆ k < r, MeasurableSpace.comap (fun ω : ℕ → B => ω k) inferInstance
    exact le_iSup_of_le j (le_iSup_of_le (mem_range.1 hj) le_rfl)
  exact hle _ ⟨{x j},MeasurableSet.singleton _,rfl⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- The full experiment uses independent pre-supplied coin and proposal
streams. A realized prior history is precisely a rectangle of prefix
cylinders, fixing no unread proposal and no future coin. -/
theorem history_fiber_rectangle (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (i : ℕ) :
    {p : (ℕ → Bool) × (ℕ → A) |
        revealHistory W allowed p.1 p.2 i = revealHistory W allowed coin proposal i} =
      (streamCylinder coin i).prod
        (streamCylinder proposal (revealHistory W allowed coin proposal i).proposals.length) := by
  ext p
  have H := revealed_history_cylinder W allowed coin p.1 proposal p.2 i
  constructor
  · intro h
    obtain ⟨hc,hp⟩ := H.1 h.symm
    exact ⟨fun j hj => (hc j hj).symm,fun j hj => (hp j hj).symm⟩
  · rintro ⟨hc,hp⟩
    exact (H.2 ⟨fun j hj => (hc j hj).symm,fun j hj => (hp j hj).symm⟩).symm

/-- The actual fresh trial coin and next unread proposal are jointly
independent of any realized previous history. The factorization is
proved at the history-cylinder level on the true product experiment,
not by assuming the resulting accepted proposals are iid. -/
theorem history_fresh_pair_probability (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (p : PMF A) (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (coin : ℕ → Bool) (proposal : ℕ → A) (i : ℕ)
    (C : Set Bool) (S : Set A) (hC : MeasurableSet C) (hS : MeasurableSet S) :
    let r := (revealHistory W allowed coin proposal i).proposals.length
    let ν := (Measure.infinitePi (fun _ : ℕ => (trialPMF α hα0 hα1).toMeasure)).prod
      (Measure.infinitePi (fun _ : ℕ => p.toMeasure))
    let H := {ω : (ℕ → Bool) × (ℕ → A) |
      revealHistory W allowed ω.1 ω.2 i = revealHistory W allowed coin proposal i}
    ν (H ∩ {ω | ω.1 i ∈ C ∧ ω.2 r ∈ S}) =
      ν H * (trialPMF α hα0 hα1).toMeasure C * p.toMeasure S := by
  let r := (revealHistory W allowed coin proposal i).proposals.length
  let μc := Measure.infinitePi (fun _ : ℕ => (trialPMF α hα0 hα1).toMeasure)
  let μp := Measure.infinitePi (fun _ : ℕ => p.toMeasure)
  let HC := streamCylinder coin i
  let HP := streamCylinder proposal r
  have hrect := history_fiber_rectangle W allowed coin proposal i
  have hcM := streamCylinder_measurable coin i
  have hpM := streamCylinder_measurable proposal r
  have hc := deferred_proposal_probability (trialPMF α hα0 hα1) i HC hcM C hC
  have hp := deferred_proposal_probability p r HP hpM S hS
  change (μc.prod μp) (_ ∩ {ω | ω.1 i ∈ C ∧ ω.2 r ∈ S}) = _
  rw [hrect]
  have heq : HC.prod HP ∩ {ω : (ℕ → Bool) × (ℕ → A) | ω.1 i ∈ C ∧ ω.2 r ∈ S} =
      (HC ∩ (fun ω => ω i) ⁻¹' C) ×ˢ (HP ∩ (fun ω => ω r) ⁻¹' S) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.prod, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_preimage]
    tauto
  rw [heq]
  change (μc.prod μp) ((HC ∩ (fun ω => ω i) ⁻¹' C) ×ˢ (HP ∩ (fun ω => ω r) ⁻¹' S)) =
    (μc.prod μp) (HC ×ˢ HP) * (trialPMF α hα0 hα1).toMeasure C * p.toMeasure S
  rw [Measure.prod_prod, Measure.prod_prod, hc, hp]
  ac_rfl

end
end MultiplicationBudget.RollingFourier
