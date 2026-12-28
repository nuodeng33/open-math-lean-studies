module

public import StructureCompetition.PencilSelection.FirstMatrix

/-!
# A dyadic witness for the dominant first projection

PENCIL-SELECTION.md §4. Take H = X^8 + X^4/2, L = X^4 - X^2/2,
C = X^3/2 and first-factor shift 1/2. All remaining slots are zero.
The matrix entries below are in units of 1/16. This witness only
establishes dominance of a polynomial map on the entire source.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def minorSeed : List ℤ :=
  (List.range 43).map fun i => if i=3 ∨ i=19 ∨ i=30 then 2^223 else 0

def minorData : List (List ℤ) := [
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,64,0,-16,0,-48,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-64,0,-64,0,16,0,56,0],
  [0,0,0,0,0,0,0,64,0,0,0,-32,0,0,0,16,0,0,0,-8,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-32,0,-32,0,16,0,32,0],
  [0,0,0,0,0,0,0,32,0,0,0,-16,0,0,0,8,0,0,8,-4,4,0,-6],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-32,0,-24,0,16,0,22,0],
  [0,0,0,0,0,0,0,64,0,0,0,-32,0,0,0,16,32,0,32,-8,-16,0,-32],
  [0,0,0,0,0,0,0,-96,0,0,0,48,0,0,32,-24,0,0,-40,12,-4,0,34],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,32,0,-8,0,-24,0,-2,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,32,0,0,0,-32,0,-8,0,20,0,10],
  [0,0,0,0,0,0,0,128,0,0,0,-32,0,0,0,-16,0,-24,0,8,-16,22,-16],
  [0,0,0,0,0,0,0,0,0,0,32,0,0,0,-16,0,0,0,8,0,0,0,-4],
  [0,0,0,0,0,0,0,0,0,32,0,0,0,-16,0,0,0,8,0,0,0,-4,-4],
  [0,0,0,0,0,0,0,0,32,0,0,0,-16,0,0,32,8,32,0,-8,-4,-28,0],
  [0,0,0,0,0,0,32,0,0,0,-16,0,0,0,8,16,0,16,-4,-8,0,-16,2],
  [0,0,0,0,0,32,0,-16,0,-16,0,8,0,8,0,-4,0,-4,-4,2,-2,2,5],
  [0,0,0,0,32,0,0,0,-16,0,0,0,8,0,0,0,-4,-4,0,-4,2,3,0],
  [0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,-128,0,0,0,64,0,0,0,-32,0,0,0,16,16,0,16]]

def minorWeight (i : ℕ) : List ℤ :=
  (minorData[i]?.getD []).map (fun a => a*2^220)

theorem minorSeed_good : seedGood minorSeed := by unfold seedGood;decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem minor_valid : checkCount (fun i => checkFirstRow minorSeed (minorWeight i) i) 23 = true :=
  by decide +kernel

theorem first_dominant : firstDominant :=
  dominant_of_error (first_certified minorSeed_good minor_valid)

end
end StructureCompetition.PencilSelection
