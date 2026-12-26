import UpperComplete
namespace MF25.ChapterSix.UpperComplete
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps
open StructureCompetition.RealProjection MeasureTheory MF25.ChapterSix.RealHistory
noncomputable section
set_option maxRecDepth 16384
private theorem listed32_eight : ∀ l∈listed32, l.length=8 := by decide +kernel
theorem listed32_subset_full : wordUnion56 listed32 ⊆ full56 := by
  rintro x ⟨l,hl,hn,V,h,hp⟩
  exact ⟨hn,V,listed32_eight _ hl ▸ h.program,hp⟩
/-- Exact Euclidean-density equivalence for degree-56 coefficient vectors in the
original eight-product program. The right side uses genuine chronological
GateHistory images, not an assumed covering by a free parameter chart. -/
theorem original_density_iff_words (cert : Table56.sieve table60 8 []=true) :
    Dense full56 ↔ Dense (wordUnion56 listed32) := by
  constructor
  · intro hf
    have H := interior_eq_empty_iff_dense_compl.mp (original_minus_32 cert).empty
    apply (hf.inter_of_isOpen_right H isClosed_closure.isOpen_compl).mono
    rintro x ⟨hx,ho⟩
    by_contra hn
    exact ho (subset_closure ⟨hx,hn⟩)
  · exact fun h=>h.mono listed32_subset_full
#print axioms original_density_iff_words
end
end MF25.ChapterSix.UpperComplete
