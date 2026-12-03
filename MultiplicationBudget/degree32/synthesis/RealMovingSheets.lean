import Mathlib.Tactic

namespace MF25.RealMovingSheets

/-- Occupancy of the four opposite pairs in a balanced eight-root group. -/
abbrev Masks (m : ℕ) : Finset (Finset (Fin 4)) :=
  (Finset.univ : Finset (Fin 4)).powersetCard m

def reflectPositive (j : Fin 4) : Fin 4 := -j
def reflectNegative (j : Fin 4) : Fin 4 := -1-j
def realMasks (m : ℕ) (c : Fin 4 → Fin 4) :=
  ((Masks m).filter (fun s => s.image c = s)).card

theorem balanced_counts :
    4 + 36 + 4 = (44:ℕ) ∧
    (Nat.choose 12 6 - 44) = 880 ∧ (462*8-880)/8=352 := by decide

theorem positive_counts :
    realMasks 1 reflectPositive=2 ∧ realMasks 2 reflectPositive=2 ∧
    realMasks 3 reflectPositive=2 := by decide

theorem negative_counts :
    realMasks 1 reflectNegative=0 ∧ realMasks 2 reflectNegative=2 ∧
    realMasks 3 reflectNegative=0 := by decide

end MF25.RealMovingSheets
#print axioms MF25.RealMovingSheets.balanced_counts
#print axioms MF25.RealMovingSheets.positive_counts
#print axioms MF25.RealMovingSheets.negative_counts
