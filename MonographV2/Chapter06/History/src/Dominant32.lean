import OtherImages56
import AllStrictWords

/-! Theorem 6.10 in the space of 57 real coefficients. -/
namespace MF25.ChapterSix.EightFlags
open Set StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps
open RealHistory PhysicalWord
noncomputable section
set_option maxRecDepth 8192

def fullDimensional : Set GateWord :=
  {l | l.length ≤ 8 ∧ (interior {x | word56 l x}).Nonempty}

theorem full_dimensional_iff (l : GateWord) :
    l ∈ fullDimensional ↔ l ∈ listed32 := by
  constructor
  · rintro ⟨hl, hi⟩
    exact full_dimension_necessary hl hi
  · intro hl
    obtain ⟨U, ho, ⟨x, hx⟩, sub⟩ := all_strict_open l hl
    exact ⟨(literal_profile.2.1 l hl).1.le, x, interior_maximal sub ho hx⟩

theorem dominant_histories_at_56 :
    fullDimensional = (listed32 : Set GateWord) ∧
    listed32.card = 32 ∧
    (∀ l ∈ listed32, l.length = 8 ∧ (headPairs l).card = 7 ∧
      (∀ z ∈ gatePivots l, z ≤ 56) ∧ respectsHeads l = true) ∧
    (listed32.filter (fun l => deeper l = true)).card = 9 ∧
    (listed32.filter (fun l => deeper l = false)).card = 23 ∧
    Thin otherImages :=
  ⟨Set.ext full_dimensional_iff, literal_profile.1, literal_profile.2.1,
    literal_profile.2.2.1, literal_profile.2.2.2, all_other_images_thin⟩

#print axioms full_dimensional_iff
#print axioms dominant_histories_at_56
end
end MF25.ChapterSix.EightFlags
