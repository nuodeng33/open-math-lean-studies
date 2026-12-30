import KSFullDgAll

namespace KSSheet
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift shift shiftZero shiftPlus sector reset)
open KSDeck (Γ V Sec)
open KSSeed (Period displacement)
open KSSingle (coords project mark)

def axis (b : Bool) : Period →+ Δ where
  toFun x := if b then ((0,x),0) else ((x,0),0)
  map_zero' := by cases b <;> rfl
  map_add' _ _ := by cases b <;> rfl

theorem split (b : Bool) (a : Δ) : project b a + axis b (mark b a) = a := by
  obtain ⟨⟨x,y⟩,z⟩ := a
  cases b <;> simp [axis,project,mark]

theorem read (b : Bool) (d : Period) : mark b (axis b d) = d := by cases b <;> rfl

theorem combine (b : Bool) (a q : Δ) : mark b (a+q) = mark b a + mark b q := by
  cases b <;> rfl

theorem retains (b : Bool) (m : Period) (a : Δ) :
    axis b m + a = project b a + axis b (m+mark b a) := by
  rw [map_add,add_comm (axis b m) (axis b (mark b a)),←add_assoc,split,add_comm]

def clear (b : Bool) (m : Period) (z : V) := shift (-(axis b m)) z

theorem clearAdd (b : Bool) (m : Period) (a : Δ) (z : V) :
    clear b (m+mark b a) (shift a z) = shift (project b a) (clear b m z) := by
  rw [clear,clear,←shiftPlus,←shiftPlus]
  congr 1
  have h := retains b m a
  calc
    _ = -axis b m + (axis b m + a) - axis b (m+mark b a) := by abel
    _ = _ := by rw [h]; abel

theorem resetClear (b : Bool) (m : Period) (z : V) :
    shift (axis b m) (clear b m z) = z := by
  rw [clear,←shiftPlus,neg_add_cancel,shiftZero]

theorem actualCoords (b : Bool) (m : Period) (z : V) :
    coords b (clear b m z) = coords b z - displacement m := by
  rw [clear,KSCob.shiftValue,←map_neg,read]
  change _ + KSDeck.holonomy (-m) = _ - KSDeck.holonomy m
  rw [map_neg,sub_eq_add_neg]

theorem atSupport (b : Bool) (m : Period) (z : V) :
    KSReframe.normal b (clear b m z) ↔ coords b z = displacement m := by
  rw [KSCob.normal,actualCoords,sub_eq_zero]

end
end KSSheet