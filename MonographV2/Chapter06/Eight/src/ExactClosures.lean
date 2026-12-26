import OriginalDensity
namespace MF25.ChapterSix.UpperComplete
open Set Polynomial StructureCompetition StructureCompetition.IsolatedGaps StructureCompetition.PencilSelection MF25.ChapterSix.RealHistory
noncomputable section
/-- In a finite list, one fixed chronological word approximates a target at every precision:
this does not select a common word for all targets or bound its parameters. -/
theorem finite_exact_approximation {S : Finset GateWord} {x : VectorAt 56} :
    x∈closure (wordUnion56 S) ↔ ∃ l∈S, ∀ ε : ℝ, 0<ε → ∃ y, word56 l y ∧ dist x y<ε := by
  classical
  have he : wordUnion56 S = ⋃ l∈S, {y | word56 l y} := by ext y;simp [wordUnion56]
  rw [he,S.closure_biUnion]
  simp only [Set.mem_iUnion,exists_prop,Metric.mem_closure_iff,Set.mem_ofPred_eq]
theorem dense_iff_fixed_word_approximation (cert : Table56.sieve table60 8 []=true) :
    Dense full56 ↔ ∀ x : VectorAt 56, ∃ l∈listed32, ∀ ε : ℝ, 0<ε →
      ∃ y, word56 l y ∧ dist x y<ε := by
  rw [original_density_iff_words cert]
  exact forall_congr' fun _ => finite_exact_approximation
#print axioms dense_iff_fixed_word_approximation
end
end MF25.ChapterSix.UpperComplete
