import FinalSieve
import UnlistedWord

/-! The two published tables use identical entries. This connects
    the full finite calculation to the geometric exclusions. -/
namespace MF25.ChapterSix.OriginalEndpoint
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection
open StructureCompetition.IsolatedGaps StructureCompetition.RealProjection
open RealHistory UpperComplete
noncomputable section
set_option maxRecDepth 16384

theorem same_table : Table56.roster = table60 := rfl

theorem verified_table : Table56.sieve table60 8 [] = true :=
  same_table ▸ Table56.row0_0

theorem outside_thin : Thin (full56 \ wordUnion56 listed32) :=
  original_minus_32 verified_table

theorem complete_density : Dense full56 ↔ Dense (wordUnion56 listed32) :=
  original_density_iff_words verified_table

#print axioms same_table
#print axioms verified_table
#print axioms outside_thin
#print axioms complete_density

end
end MF25.ChapterSix.OriginalEndpoint
