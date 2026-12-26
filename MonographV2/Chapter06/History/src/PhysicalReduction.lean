import ExactClosures
import OriginalEndpoint

namespace MF25.ChapterSix.OriginalEndpoint
open StructureCompetition.IsolatedGaps
open MF25.ChapterSix.RealHistory MF25.ChapterSix.UpperComplete

theorem exact_target_reduction :
    Dense full56 ↔ ∀ x : VectorAt 56, ∃ l ∈ listed32, ∀ ε : ℝ, 0 < ε →
      ∃ y, word56 l y ∧ dist x y < ε :=
  dense_iff_fixed_word_approximation verified_table

#print axioms exact_target_reduction
end MF25.ChapterSix.OriginalEndpoint
