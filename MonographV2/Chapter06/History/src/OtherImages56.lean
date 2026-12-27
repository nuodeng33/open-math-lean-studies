import AllFlagFibers
import ShapeOf32

/-! A single proper algebraic exceptional set for all other histories,
    including targets also attained by one of the listed histories. -/
namespace MF25.ChapterSix.EightFlags
open Set StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps
open RealHistory UpperComplete FlagFiber
noncomputable section
set_option maxRecDepth 8192

def otherImages : Set (VectorAt 56) :=
  {x | ∃ l : GateWord, l.length ≤ 8 ∧ l ∉ listed32 ∧ word56 l x}

theorem all_other_images_thin : Thin otherImages := by
  classical
  let outside := (candidateWords 8).filter (fun l => l.length ≤ 8 ∧ l ∉ listed32)
  have pointwise (l : outside) : Good (fun x => ¬word56 l.val x) := by
    obtain ⟨_, hl, hn⟩ := Finset.mem_filter.mp
      (show l.val ∈ (candidateWords 8).filter (fun a => a.length ≤ 8 ∧ a ∉ listed32) from l.property)
    obtain ⟨f, hf, ha, hz⟩ := unlisted_word_thin hl hn OriginalEndpoint.verified_table
    exact ⟨f, hf, ha, fun x hx hit => hx (hz x (subset_closure hit))⟩
  obtain ⟨g, hg, ha, hz⟩ := Good.all pointwise
  refine ⟨g, hg, ha, ?_⟩
  have sub : otherImages ⊆ {x | g x = 0} := by
    rintro x ⟨l, hl, hn, hit⟩
    change g x = 0
    by_contra hx
    obtain ⟨V, hist, _⟩ := hit.2
    have member : l ∈ outside :=
      Finset.mem_filter.mpr ⟨candidate_complete hist hl, hl, hn⟩
    exact hz x hx ⟨l, member⟩ hit
  exact fun _ hx => closure_minimal sub (isClosed_eq (polynomial_continuous hg) continuous_const) hx

theorem full_dimension_necessary {l : GateWord} (hl : l.length ≤ 8)
    (h : (interior {x | word56 l x}).Nonempty) : l ∈ listed32 := by
  by_contra hn
  obtain ⟨x, hx⟩ := h
  have incl : {y | word56 l y} ⊆ closure otherImages :=
    fun _ hy => subset_closure ⟨l,hl,hn,hy⟩
  have no := interior_mono incl hx
  rw [all_other_images_thin.empty] at no
  exact no

#print axioms all_other_images_thin
#print axioms full_dimension_necessary
end
end MF25.ChapterSix.EightFlags
