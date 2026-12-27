import SevenActualCellProbability
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1000000

/-- Exact original 37 anchor coordinates: coordinate 0 is row42, then
the literal descending list of the other 36 coefficients. -/
def originalSevenWeight (i:Fin 37) : ℕ :=
  if i=0 then 2 else 44-sevenSlotAt (i.val-1)

theorem originalSevenWeight_pos : ∀ i:Fin 37,0<originalSevenWeight i := by decide +kernel
theorem originalSevenWeight_sum : ∑ i:Fin 37,originalSevenWeight i=812 := by decide +kernel
theorem originalSevenWeight_zero : originalSevenWeight 0=2 := by rfl
theorem originalSevenWeight_succ (i:Fin 36) :
    originalSevenWeight i.succ=44-sevenSlotAt i.val := by
  simp [originalSevenWeight,Fin.succ_ne_zero]

/-- Moving the true maximizing coordinate to the radial chart's coordinate
zero is a reindexing, not a change of weights or underlying measure. -/
def reindexedSevenWeight (a:Fin 37) (i:Fin 37) : ℕ :=
  originalSevenWeight (Equiv.swap 0 a i)

theorem reindexedSevenWeight_zero (a:Fin 37) :
    reindexedSevenWeight a 0=originalSevenWeight a := by simp [reindexedSevenWeight]

theorem reindexedSevenWeight_sum (a:Fin 37) :
    ∑ i:Fin 37,reindexedSevenWeight a i=812 := by
  unfold reindexedSevenWeight
  exact (Equiv.sum_comp (Equiv.swap (0:Fin 37) a) originalSevenWeight).trans originalSevenWeight_sum

theorem reindexedSevenWeight_pos (a i:Fin 37) : 0<reindexedSevenWeight a i :=
  originalSevenWeight_pos _

def sevenAnchorPermutation (a:Fin 37) : (Fin 37→ℝ) ≃ᵐ (Fin 37→ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin 37=>ℝ) (Equiv.swap 0 a)

theorem sevenAnchorPermutation_measurePreserving (a:Fin 37) :
    MeasurePreserving (sevenAnchorPermutation a) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin 37=>ℝ) (Equiv.swap 0 a)

#print axioms originalSevenWeight_pos
#print axioms originalSevenWeight_sum
#print axioms reindexedSevenWeight_sum
#print axioms sevenAnchorPermutation_measurePreserving
end
end ChapterSixVolume
