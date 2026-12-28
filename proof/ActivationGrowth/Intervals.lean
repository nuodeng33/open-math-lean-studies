module

public import ActivationGrowth.Price
public import Mathlib.Data.Int.Interval

/-! The source has `J_k=[k-8,k+11]`. This has 20 closed integer
endpoints, but continuous length 19, hence 19 full unit cells. The old
`FrequencyPacking.cells` has exactly 3 distinct indices and is not this cover. -/
@[expose] public section
namespace MultiplicationBudget.ActivationGrowth
open Finset

def wideEndpoints (k : ℕ) : Finset ℤ := Icc ((k:ℤ)-8) ((k:ℤ)+11)
def wideUnitCells (k : ℕ) : Finset ℤ := Ico ((k:ℤ)-8) ((k:ℤ)+11)
def shortUnitCells (k : ℕ) : Finset ℤ := Ico ((k:ℤ)-2) ((k:ℤ)+1)

lemma wideEndpoints_card (k : ℕ) : (wideEndpoints k).card = 20 := by
  rw [wideEndpoints,Int.card_Icc]
  rw [show (k:ℤ)+11+1-((k:ℤ)-8) = 20 by omega]
  decide +kernel

lemma wideUnitCells_card (k : ℕ) : (wideUnitCells k).card = 19 := by
  rw [wideUnitCells,Int.card_Ico]
  rw [show (k:ℤ)+11-((k:ℤ)-8) = 19 by omega]
  decide +kernel

lemma shortUnitCells_card (k : ℕ) : (shortUnitCells k).card = 3 := by
  rw [shortUnitCells,Int.card_Ico]
  rw [show (k:ℤ)+1-((k:ℤ)-2) = 3 by omega]
  decide +kernel

end MultiplicationBudget.ActivationGrowth
