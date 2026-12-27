module

public import BCWire.Images

/-! PAIR-CHARTS. The three chart infima are compared at a single target, before any sphere maximum. -/
@[expose] public section
namespace MultiplicationBudget.BCWire
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open AScalar BCScalar

open Metric

def unionImage : Set Coefficients := AScalar.rawImage ∪ (imageSet .B ∪ imageSet .C)
def game (y : Coefficients) :=
  min (⨅ z : AScalar.Candidate, AScalar.score y z) (min (value .B y) (value .C y))

lemma nonempty_A : AScalar.rawImage.Nonempty := ⟨_,0,rfl⟩

lemma nonempty_union : unionImage.Nonempty := nonempty_A.mono subset_union_left

lemma distance_union (y : Coefficients) {S T : Set Coefficients} (hs : S.Nonempty)
    (ht : T.Nonempty) : infDist y (S ∪ T) = min (infDist y S) (infDist y T) := by
  apply le_antisymm
  · refine le_min ((le_infDist hs).mpr ?_) ((le_infDist ht).mpr ?_)
    · exact fun _ h => infDist_le_dist_of_mem (Or.inl h)
    exact fun _ h => infDist_le_dist_of_mem (Or.inr h)
  apply (le_infDist (hs.mono subset_union_left)).mpr
  rintro z (h|h)
  · exact (min_le_left _ _).trans (infDist_le_dist_of_mem h)
  exact (min_le_right _ _).trans (infDist_le_dist_of_mem h)

theorem competition (y : Coefficients) : infDist y (closure unionImage) = game y := by
  have h : (imageSet .B ∪ imageSet .C).Nonempty := (nonempty_image _).mono subset_union_left
  rw [infDist_closure,unionImage,distance_union y nonempty_A h,distance_union y
    (nonempty_image .B) (nonempty_image .C),raw_distance,raw_distance,←infDist_closure
      (s := AScalar.rawImage),AScalar.wire_distance]
  rfl

theorem dense_iff : Dense unionImage ↔ ∀ y, game y = 0 := by
  have eq (y : Coefficients) : y ∈ closure unionImage ↔ game y = 0 := by
    rw [←competition,infDist_closure,mem_closure_iff_infDist_zero nonempty_union]
  exact ⟨fun h y => (eq y).mp (h y),fun h y => (eq y).mpr (h y)⟩

lemma continuous_game : Continuous game := by
  rw [←show (fun y => infDist y (closure unionImage)) = game from funext competition]
  exact continuous_infDist_pt _

end
end MultiplicationBudget.BCWire
