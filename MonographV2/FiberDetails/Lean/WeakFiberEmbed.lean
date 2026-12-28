import WeakFiberChart
import StructureCompetition.PencilSelection.SeedFamily

/-! In the one-mark family the product of the two quartic tails may
contain an octic. Transfer each such term to the preceding H column
before taking sextic coefficients. -/
namespace StructureCompetition.PencilSelection.WeakFiber
open Polynomial Module Filter Topology
open scoped ContDiff Polynomial
noncomputable section

def cut (i : ℕ) (z : Target) :=
  C (slot (i+2) z)*X^2 + C (slot (i+3) z)*X

def small (i : ℕ) (z : Target) :=
  C (slot (i+1) z)*X^4 + cut i z

def middle (z : Target) : ℝ[X] :=
  (small 7 z + small 11 z + C (slot 31 z))*(seedPrefix z).L -
    C (slot 8 z + slot 12 z)*(seedPrefix z).H +
    C (slot 7 z)*small 11 z + C (slot 11 z)*small 7 z +
    C (slot 30 z)*seedLow 16 z + C (slot 32 z + slot 8 z*slot 12 z)

def bottom (z : Target) : ℝ[X] :=
  small 7 z * small 11 z - C (slot 8 z*slot 12 z)*(seedPrefix z).H +
    C (slot 30 z)*seedLow 23 z + small 32 z + C (slot 36 z)

def liftSeed (z : Target) : Input :=
  (![(-1/2:ℝ),slot 0 z,slot 1 z,slot 2 z,slot 3 z,slot 4 z,slot 5 z,slot 6 z],
   (slot 7 z + slot 11 z + slot 30 z,
    slot 7 z*slot 11 z + slot 30 z*slot 15 z + (slot 8 z + slot 12 z),
    collect (middle z),collect (bottom z)),
   (slot 15 z,collect (seedLow 16 z),collect (seedLow 23 z)),
   ![slot 37 z,slot 38 z,slot 39 z,slot 40 z,slot 41 z,slot 42 z])

set_option maxHeartbeats 850000 in
theorem middle_bound (z : Target) : (middle z).natDegree ≤ 6 := by
  simp only [middle,small,cut,seedPrefix,seedLow,Prefix.L,quartic,Prefix.H,map_add,map_mul]
  ring_nf
  compute_degree!

set_option maxHeartbeats 850000 in
theorem bottom_bound (z : Target) : (bottom z).natDegree ≤ 6 := by
  simp only [bottom,small,cut,seedPrefix,seedLow,Prefix.H,map_mul]
  ring_nf
  compute_degree!

theorem head_lift (z : Target) : head (liftSeed z) = seedPrefix z := rfl

theorem low_lift (z : Target) : low (liftSeed z) = seedG z := by
  simp only [low,head_lift]
  unfold liftSeed
  rw [short_collect (seedLow_le 16 z),short_collect (seedLow_le 23 z)]
  rfl

theorem residue_lift (z : Target) : residue (liftSeed z) = seedV 37 z := rfl

theorem seedU_split (j : ℕ) (z : Target) :
    seedU j z = C (slot j z)*(seedPrefix z).H + small j z := by
  unfold seedU small cut; ring

set_option maxHeartbeats 1000000 in
theorem high_lift (z : Target) : high (liftSeed z) = seedF z := by
  simp only [high,head_lift]
  unfold liftSeed
  dsimp only
  rw [short_collect (middle_bound z),short_collect (bottom_bound z)]
  simp only [seedF,seedA,seedG,seedV,seedU_split,middle,bottom,map_add,map_mul,
    Prefix.T,Nat.reduceAdd]
  ring

theorem output_lift (r : ℝ) : output r ∘ liftSeed = weight r ∘ seedMap := by
  funext z
  simp only [Function.comp_apply,output,result,high_lift,low_lift,residue_lift]
  rfl

end
end StructureCompetition.PencilSelection.WeakFiber
