import Signals421Data
import Blocks421Data
import Mathlib.Tactic.FinCases

/-! The same four linear normal rows and first entries of the velocities
appear for each of the three scale residues. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

def speedTable421 : Fin 7 → ZMod 421 := ![308,58,201,76,233,310,254]

def rowTable421 : Matrix (Fin 4) (Fin 4) (ZMod 421) :=
  Matrix.of ![![140,400,16,359],![353,189,264,65],![332,173,328,38],![309,137,98,152]]

def smallSlot421 (j : Fin 4) : Fin 39 := ![0,3,7,11] j

def mixedSlot421 (h : Fin 3) : Fin 7 := ⟨4+h.val, by omega⟩

theorem normal_values421 (s : Fin 3) :
    (∀ j, C s 3 38 (smallSlot421 j) = rowTable421 0 j) ∧
    ∀ h j, C s (mixedSlot421 h) 37 (smallSlot421 j) = rowTable421 h.succ j := by
  fin_cases s <;> decide +kernel

theorem speed_values421 (s : Fin 3) (i : Fin 7) :
    dotProduct (d s i) (fun r => C s i r 0) = speedTable421 i := by
  fin_cases s <;> fin_cases i <;> decide +kernel

theorem speed_injective421 : Function.Injective speedTable421 := by decide +kernel

theorem odd_values421 (s j : Fin 3) :
    let i := mixedSlot421 j
    q s i ≠ dotProduct (d s i) ((C s i).mulVec (p s i)) := by
  fin_cases s <;> fin_cases j <;> decide +kernel

#print axioms normal_values421
#print axioms speed_values421
#print axioms speed_injective421
#print axioms odd_values421
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
