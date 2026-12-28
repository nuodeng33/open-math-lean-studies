import Signals421Values

/-! The three displayed odd coefficients for the first selected column. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

theorem odd_residues421 (s j : Fin 3) :
    let i := mixedSlot421 j
    q s i - dotProduct (d s i) ((C s i).mulVec (p s i)) = (![388,75,227] : Fin 3 → ZMod 421) j := by
  fin_cases s <;> fin_cases j <;> decide +kernel

#print axioms odd_residues421
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
