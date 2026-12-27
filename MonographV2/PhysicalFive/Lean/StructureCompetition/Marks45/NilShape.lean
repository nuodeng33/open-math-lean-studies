module

public import StructureCompetition.Marks45.Pure

/-!
# The exact nilpotent triangular coordinate change

NIL-PHYSICAL-44.md §3. Replace the four intercepts numbered 0, 7,
8, 9 by the coefficients of the nilpotent projected factor at slots
16, 12, 8, 4. The actual counted shape still uses the physical table.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def nilValues (z : Chart) : Fin 4 → ℝ :=
  ![pure4 z,pure3 z,pure2 z,z.2.1 9]

theorem nil_shape (z : Chart) : shape 0 z = nilValues z := by
  funext i
  have hs : shapeSlot i = 4*(4-i.val) := by fin_cases i <;> rfl
  rw [shape,hs,nil_factor,pure_formula]
  fin_cases i <;> norm_num [nilValues,coeff_X_pow,coeff_X,coeff_C_mul,coeff_C]

def setFour (d : Thirteen) (w : Fin 4 → ℝ) : Thirteen :=
  ![w 0,d 1,d 2,d 3,d 4,d 5,d 6,w 1,w 2,w 3,d 10,d 11,d 12]

def getFour (d : Thirteen) : Fin 4 → ℝ := ![d 0,d 7,d 8,d 9]

def replaceFour (z : Chart) (w : Fin 4 → ℝ) : Chart :=
  (z.1,setFour z.2.1 w,z.2.2)

theorem set_get (d : Thirteen) : setFour d (getFour d) = d := by
  funext i
  fin_cases i <;> rfl

theorem replace_get (z : Chart) : replaceFour z (getFour z.2.1) = z := by
  rw [replaceFour,set_get]

theorem replace_replace (z : Chart) (v w : Fin 4 → ℝ) :
    replaceFour (replaceFour z v) w = replaceFour z w := rfl

def removeOffsets (z : Chart) : Fin 4 → ℝ :=
  let x := z.2.1 0-offset4 z
  ![x,z.2.1 7-offset3 z x,z.2.1 8-offset2 z x,z.2.1 9]

def enterNil (z : Chart) := replaceFour z (shape 0 z)
def leaveNil (z : Chart) := replaceFour z (removeOffsets z)

theorem enter_nil_values (z : Chart) : getFour (enterNil z).2.1 = shape 0 z := by
  funext i
  fin_cases i <;> rfl

end
end StructureCompetition.Marks45
