module

public import StructureCompetition.Marks45.NilShape

/-!
# Global invertibility of the four intercept substitutions

NIL-PHYSICAL-44.md §3. The inverse first recovers x and then each
of the three pure readouts. Neither table nor position variables
are inverted in this triangular change.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem remove_enter (z : Chart) : removeOffsets (enterNil z) = getFour z.2.1 := by
  have eq : (enterNil z).2.1 0 - offset4 (enterNil z) = z.2.1 0 := by
    rw [enterNil,nil_shape]
    exact add_sub_cancel_right _ _
  unfold removeOffsets
  dsimp only
  rw [eq,enterNil,nil_shape]
  funext i
  fin_cases i
  · rfl
  · exact add_sub_cancel_right _ _
  · exact add_sub_cancel_right _ _
  rfl

theorem restore_pure (z : Chart) : shape 0 (leaveNil z) = getFour z.2.1 := by
  rw [nil_shape]
  funext i
  fin_cases i
  · exact sub_add_cancel _ _
  · exact sub_add_cancel _ _
  · exact sub_add_cancel _ _
  rfl

theorem enter_leave (z : Chart) : enterNil (leaveNil z) = z := by
  rw [enterNil,restore_pure,leaveNil,replace_replace,replace_get]

theorem leave_enter (z : Chart) : leaveNil (enterNil z) = z := by
  rw [leaveNil,remove_enter,enterNil,replace_replace,replace_get]

def nilEquiv : Chart ≃ Chart where
  toFun := enterNil
  invFun := leaveNil
  left_inv := leave_enter
  right_inv := enter_leave

end
end StructureCompetition.Marks45
