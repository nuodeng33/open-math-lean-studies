module

public import StructureCompetition.ThreeShared.MenuGap
public import StructureCompetition.PencilSelection.Unique

/-! Individual fifth and sixth limits required of any approximating flag, including all later budgets. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

namespace Aligned

variable {k : ℕ} {S : Reg} (D : Aligned k S)

theorem limits_pair :
    limits (D.layer 5) = fifth ∧ limits (D.layer 6) = W := by
  have hf := D.limit_five_of_direction
    (fun _ h f => fifth_subset D.normal (Eventually.of_forall (D.next 4 (by omega))) h f)
  exact ⟨hf,D.limit_six_of_A (show A ∈ limits (D.layer 5) by rw [hf]; exact new_mem _ _)⟩

theorem prescribed : Approaches (D.layer 5) A ∧ Approaches (D.layer 6) G :=
  D.forced_pair (fun _ h f =>
    fifth_subset D.normal (Eventually.of_forall (D.next 4 (by omega))) h f)

end Aligned

theorem tower_size (k : ℕ) : finrank ℝ (tower k) = 6+k+2 := by
  rw [tower_rank]
  omega

theorem tower_shared (k : ℕ) : Shared (tower k) (6+k+1) := by
  rw [show 6+k+1 = 7+k by omega]
  exact ⟨_,full_program _,output_contains _⟩

end

end StructureCompetition.ThreeShared
