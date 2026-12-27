import SevenAnchorIndexIdentity
import SevenActualCellProbability
import Mathlib.Basic.ENNReal.BigOperators
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

private theorem anchorLower_nonnegative (r s:ℝ) : 0≤anchorLower r s := by
  unfold anchorLower
  split
  · norm_num
  · split <;> norm_num

private theorem actualRowAt (n m i:ℕ) (hi:i<36) :
    (slots.map (rowData n m))[i]! = rowData n m (sevenSlotAt i) := by
  have hs : i<slots.length := by simpa only [sevenSlots_length] using hi
  have hm : i<(slots.map (rowData n m)).length := by simpa only [List.length_map] using hs
  rw [getElem!_pos (slots.map (rowData n m)) i hm,List.getElem_map]
  simp [sevenSlotAt,hs]

/-- Actual mixed probability factors match the real original integer-row
recurrence at all 36 valid row indices. -/
def realCellFactor (n m k:ℕ) (anchor:Option ℕ) (i:ℕ) : ℝ :=
  let row := (slots.map (rowData n m))[i]!
  if anchor=some i then rowPureAnchor n k row else rowOrd n k row

private theorem realCellFactor_nonnegative (n m k:ℕ) (anchor:Option ℕ) (i:ℕ) :
    0≤realCellFactor n m k anchor i := by
  unfold realCellFactor
  dsimp only
  split
  · exact anchorLower_nonnegative _ _
  · exact sectionLower_nonneg _ _

theorem descMixedFactor_actualRow (n m k i:ℕ) (anchor:Option ℕ) (hi:i<36) :
    descMixedFactor anchor (roundedPrefixRadius n k) (roundedPrefixShift n m k) i =
      ENNReal.ofReal (realCellFactor n m k anchor i) := by
  unfold descMixedFactor realCellFactor
  dsimp only
  rw [actualRowAt n m i hi]
  rfl

theorem mixedOrdProduct_exact (n m k:ℕ) :
    descProduct (descMixedFactor none (roundedPrefixRadius n k) (roundedPrefixShift n m k)) 36 =
      ENNReal.ofReal (ordinaryProduct n k (slots.map (rowData n m))) := by
  rw [descProduct_index,ordinaryProduct_index,List.length_map,sevenSlots_length]
  have hnon : ∀ i∈Finset.range 36, 0≤rowOrd n k (slots.map (rowData n m))[i]! := by
    intro i _
    exact sectionLower_nonneg _ _
  rw [ENNReal.ofReal_prod_of_nonneg hnon]
  apply Finset.prod_congr rfl
  intro i hi
  rw [descMixedFactor_actualRow _ _ _ _ _ (Finset.mem_range.mp hi)]
  simp [realCellFactor]

theorem mixedAnchorProduct_exact (n m k a:ℕ) :
    descProduct (descMixedFactor (some a) (roundedPrefixRadius n k) (roundedPrefixShift n m k)) 36 =
      ENNReal.ofReal (anchorIndexProduct n k (slots.map (rowData n m)) a) := by
  rw [descProduct_index]
  unfold anchorIndexProduct
  rw [List.length_map,sevenSlots_length]
  rw [ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i hi
    rw [descMixedFactor_actualRow _ _ _ _ _ (Finset.mem_range.mp hi)]
    by_cases h:i=a
    · simp [realCellFactor,h]
    · simp [realCellFactor,h,Ne.symm h]
  · intro i _
    split
    · exact anchorLower_nonnegative _ _
    · exact sectionLower_nonneg _ _

#print axioms mixedOrdProduct_exact
#print axioms mixedAnchorProduct_exact
end
end ChapterSixVolume
