import CanonicalLiteral32
import AllFlagFibers
namespace MF25.ChapterSix.EightFlags
open Set Polynomial StructureCompetition StructureCompetition.IsolatedGaps StructureCompetition.PencilSelection MeasureTheory
open MF25.ChapterSix.RealHistory MF25.ChapterSix.MainBudget MF25.ChapterSix.UpperComplete MF25.ChapterSix.PhysicalWord MF25.ChapterSix.ZeroSlack MF25.ChapterSix.FlagFiber
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 0 in
/-- Directly check the running scalar price of each of the 32 original words. -/
theorem exact_price {l : GateWord} (hl : l ∈ listed32) :
    total l + ((gatePivots l).filter (fun i => i ≤ 56)).card = 57 := by
  have all : ∀ l ∈ listed32, total l + ((gatePivots l).filter (fun i => i ≤ 56)).card = 57 := by
    decide +kernel
  exact all l hl

/-- Generically it is precisely the 32 published canonical chart images that
represent the complete degree-56 output set of the original eight gates. -/
theorem general_target_coverage :
    Good (fun x => x∈full56 ↔ ∃ i : ChartName, canonicalTarget i x) := by
  obtain ⟨g,pg,ng,thin⟩:=original_minus_32 OriginalEndpoint.verified_table
  refine ⟨g,pg,ng,?_⟩
  intro x hx
  constructor
  · intro full
    have inc : x∈wordUnion56 listed32 := by
      by_contra outside
      exact hx (thin x (subset_closure ⟨full,outside⟩))
    obtain ⟨l,hl,hw⟩:=inc
    obtain ⟨i,rfl⟩:=has_name hl
    exact ⟨i,(canonical_target_iff i x).1 hw⟩
  · rintro ⟨i,h⟩
    exact listed32_subset_full ⟨originalWord i,in_table i,(canonical_target_iff i x).2 h⟩
#print axioms exact_price
#print axioms general_target_coverage
end
end MF25.ChapterSix.EightFlags
