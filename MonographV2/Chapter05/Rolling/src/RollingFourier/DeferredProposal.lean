module
public import RollingFourier.ProposalProcess

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section
variable {A : Type} [MeasurableSpace A]

/-- On any history event measurable before the next unread coordinate
j, its fresh proposal has exactly the same original probability law.
This is the deferred-decisions step needed when a trial reads the
next unused proposal rather than a proposal attached to a fixed gate. -/
theorem deferred_proposal_probability (p : PMF A) (j : ℕ)
    (H : Set (ℕ → A)) (hH : MeasurableSet[(prefixFiltration :
      Filtration ℕ (inferInstance : MeasurableSpace (ℕ → A))) j] H)
    (S : Set A) (hS : MeasurableSet S) :
    (Measure.infinitePi (fun _ : ℕ => p.toMeasure))
      (H ∩ (fun ω => ω j) ⁻¹' S) =
      (Measure.infinitePi (fun _ : ℕ => p.toMeasure)) H * p.toMeasure S := by
  let μ := Measure.infinitePi (fun _ : ℕ => p.toMeasure)
  have hind := fresh_coord_independent p j
  have hm : MeasurableSet[MeasurableSpace.comap (fun ω : ℕ → A => ω j) inferInstance]
      ((fun ω => ω j) ⁻¹' S) := ⟨S,hS,rfl⟩
  have Hprob := (Indep_iff _ _ _).1 hind _ _ hm hH
  have hmap := Measure.infinitePi_map_eval (fun _ : ℕ => p.toMeasure) j
  have hmass : μ ((fun ω => ω j) ⁻¹' S) = p.toMeasure S := by
    rw [← Measure.map_apply (measurable_pi_apply j) hS,hmap]
  change μ (H ∩ (fun ω => ω j) ⁻¹' S) = _
  rw [Set.inter_comm,Hprob,hmass,mul_comm]

/-- A finite collection of disjoint histories, each with a different
next unread index, can be combined without conditioning on future
proposal values. If each possible history asks for a set of fresh
values with mass ≤q, the union of matching histories and fresh draws
costs ≤q times the total history mass. -/
theorem deferred_proposal_union (p : PMF A) {I : Type} (K : Finset I)
    (idx : I → ℕ) (H : I → Set (ℕ → A)) (S : I → Set A) (q : ℝ≥0∞)
    (hH : ∀ i ∈ K, MeasurableSet[(prefixFiltration :
      Filtration ℕ (inferInstance : MeasurableSpace (ℕ → A))) (idx i)] (H i))
    (hS : ∀ i ∈ K, MeasurableSet (S i))
    (hcap : ∀ i ∈ K, p.toMeasure (S i) ≤ q) :
    (Measure.infinitePi (fun _ : ℕ => p.toMeasure))
      (⋃ i ∈ K, H i ∩ (fun ω => ω (idx i)) ⁻¹' S i) ≤
      (∑ i ∈ K, (Measure.infinitePi (fun _ : ℕ => p.toMeasure)) (H i))*q := by
  apply (measure_biUnion_finset_le K _).trans
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [deferred_proposal_probability p (idx i) (H i) (hH i hi) (S i) (hS i hi)]
  gcongr; exact hcap i hi

end
end MultiplicationBudget.RollingFourier
