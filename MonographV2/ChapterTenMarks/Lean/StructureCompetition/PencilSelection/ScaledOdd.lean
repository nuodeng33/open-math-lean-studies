module

public import StructureCompetition.PencilSelection.ScaledRatio

/-!
# The odd drops and the extracted square root under dilation

PAIR-OBSTRUCTION.md §3. Each operation preserves the degree weights of
the initialized rows, including the ninth drop needed in the residue
and the fifth drop in its affine slope.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def scaledOdd (s : ℝ) (w : OddRows) : OddRows :=
  ⟨s^2*w.x2,s^3*w.x3,s^4*w.x4,s^5*w.x5,s^6*w.x6,s^7*w.x7,s^9*w.x9⟩

def scaledHalf (s : ℝ) (w : HalfRows) : HalfRows :=
  ⟨s^2*w.x2,s^3*w.x3,s^4*w.x4,s^5*w.x5,s^6*w.x6,s^7*w.x7⟩

variable (s : ℝ) (w : OddRows) (h : HalfRows)

theorem scaledOdd_div (a b : ℝ) :
    (scaledOdd s w).divide (s^2*a) (s^3*b) = scaledOdd s (w.divide a b) := by
  dsimp only [scaledOdd,OddRows.divide]
  congr 1 <;> ring

theorem scaledOdd_root : (scaledOdd s w).root = scaledHalf s w.root := by
  dsimp only [scaledOdd,scaledHalf,OddRows.root]
  congr 1 <;> ring

theorem scaledHalf_squared : (scaledHalf s h).squared = scaledOdd s h.squared := by
  dsimp only [scaledHalf,HalfRows.squared,scaledOdd]
  congr 1 <;> ring

theorem scaledOdd_residue : (scaledOdd s w).residue = s^9*w.residue := by
  rw [OddRows.residue,scaledOdd_root,scaledHalf_squared,OddRows.residue]
  simp only [scaledOdd]
  ring

theorem scaledOdd_slope (a b : ℝ) :
    (scaledOdd s w).slope (s^2*a) (s^3*b) = s^5*w.slope a b := by
  rw [OddRows.slope,scaledOdd_root,OddRows.slope]
  simp only [scaledHalf]
  ring

theorem dilate_odd (hs : s ≠ 0) (G : ℝ[X]) :
    readOdd (dilate s 20 G) = scaledOdd s (readOdd G) := by
  rw [readOdd,dilate_coeff hs (by decide : 18 ≤ 20),dilate_coeff hs (by decide : 17 ≤ 20),
    dilate_coeff hs (by decide : 16 ≤ 20),dilate_coeff hs (by decide : 15 ≤ 20),
    dilate_coeff hs (by decide : 14 ≤ 20),dilate_coeff hs (by decide : 13 ≤ 20),
    dilate_coeff hs (by decide : 11 ≤ 20)]
  rfl

end
end StructureCompetition.PencilSelection
