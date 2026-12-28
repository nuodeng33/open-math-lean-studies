module

public import StructureCompetition.ThreeShared.Normal
public import StructureCompetition.PencilSelection.Fifth

/-! The limiting fifth space is forced by its first new direction, and the limiting sixth space is exactly W. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

lemma fifth_rank : finrank ℝ fifth = 7 := by
  have ha : A ∉ V := above_bound (bounded_V P) (by rw [A_degree]; decide)
  rw [fifth,rank_augment ha,rank_V]

namespace Aligned

variable {k : ℕ} {S : Reg} (D : Aligned k S)

theorem limit_five_le : limits (D.layer 5) ≤ W := by
  intro p hp
  exact D.shape.square ⟨D.inside 5 (by omega) hp,
    square_inclusion (fourth_square_limit D.normal (D.layer_product 4 (by omega) hp))⟩

theorem limit_five_of_direction
    (dir : ∀ p : ℝ[X], p ∈ W → Approaches (D.layer 5) p → p ∈ fifth) :
    limits (D.layer 5) = fifth := by
  apply eq_of_le_of_finrank_le
  · exact fun p hp => dir p (D.limit_five_le hp) hp
  · rw [fifth_rank]
    exact D.large 5 (by omega)

theorem limit_six_of_A (ha : Approaches (D.layer 5) A) :
    limits (D.layer 6) = W := by
  apply eq_of_le_of_finrank_le
  · refine le_trans (le_inf (D.inside 6 (by omega)) ?_) D.shape.square
    intro p hp
    exact fifth_square_limit D.normal (Eventually.of_forall (D.next 4 (by omega)))
      ha (D.layer_product 5 (by omega) hp)
  · rw [W_rank]
    exact D.large 6 (by omega)

theorem forced_pair
    (dir : ∀ p : ℝ[X], p ∈ W → Approaches (D.layer 5) p → p ∈ fifth) :
    Approaches (D.layer 5) A ∧ Approaches (D.layer 6) G := by
  have ha : A ∈ limits (D.layer 5) := by
    rw [D.limit_five_of_direction dir]
    exact new_mem _ _
  exact ⟨ha,show G ∈ limits (D.layer 6) by rw [D.limit_six_of_A ha]; exact mem_G⟩

end Aligned

end
end StructureCompetition.ThreeShared
