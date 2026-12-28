import MaximaGlue
import TranslateOpen24Physical
namespace StructureCompetition.PrefixFamilies
open Set PencilSelection
noncomputable section
/-- A complete positive orbit of a single good original space suffices already. -/
theorem positive_original_row {Θ : Set Parameters} (h : ∃ θ∈Θ, ThreeRoots (sexticCubic θ))
    {S : Set ℝ} (pos : Ioi (0:ℝ) ⊆ S) : TableRow Θ S 24 24 := by
 obtain ⟨θ,i,hθ⟩:=h
 exact positive_scale_table θ i (translate24_physical_open θ i) hθ pos
#print axioms positive_original_row
end
end StructureCompetition.PrefixFamilies
