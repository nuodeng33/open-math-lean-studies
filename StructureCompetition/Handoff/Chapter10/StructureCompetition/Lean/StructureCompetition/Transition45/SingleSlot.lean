module

public import StructureCompetition.Transition45.FortyFive

/-! Move any designated column of the 39-row interpolation problem into the free scalar position. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

def singleLinear (j : Fin 39) : Slots ≃ₗ[ℝ] Track × ℝ where
  toFun x := (j.removeNth x,x j)
  invFun b := j.insertNth b.2 b.1
  left_inv x := by simp
  right_inv b := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def single (j : Fin 39) : Slots ≃L[ℝ] Track × ℝ := (singleLinear j).toContinuousLinearEquiv

theorem single_last (j : Fin 39) (x : Slots) : (single j x).2 = x j := rfl

theorem single_others (j : Fin 39) (x : Slots) (i : Fin 38) :
    (single j x).1 i = x (j.succAbove i) := rfl

theorem single_direction (j : Fin 39) (v : Track) :
    ((single j).symm (v,1)) j = 1 := by
  exact congrArg Prod.snd ((single j).apply_symm_apply (v,1))

end
end StructureCompetition.Transition45
