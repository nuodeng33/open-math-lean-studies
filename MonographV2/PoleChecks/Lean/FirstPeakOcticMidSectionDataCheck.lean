import FirstPeakOcticMidSectionData

/-! All high coefficients of the monic products agree with the given dividends. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 85000

/- Group the same convolution test according to its power of X. -/
private theorem div0_block_0 :
    ([0,1,2,3,4,5,6,7,8,9,10,11] : List ℕ).all (fun i => Nat.blt i 12 || decide
      (prod 0 T M i=Y.getD i []))=true := by decide +kernel

private theorem div0_block_12 :
    ([12] : List ℕ).all (fun i => Nat.blt i 12 || decide
      (prod 0 T M i=Y.getD i []))=true := by decide +kernel

private theorem div0_block_13 :
    ([13] : List ℕ).all (fun i => Nat.blt i 12 || decide
      (prod 0 T M i=Y.getD i []))=true := by decide +kernel

private theorem div0_block_14 :
    ([14] : List ℕ).all (fun i => Nat.blt i 12 || decide
      (prod 0 T M i=Y.getD i []))=true := by decide +kernel

private theorem div0_block_15 :
    ([15] : List ℕ).all (fun i => Nat.blt i 12 || decide
      (prod 0 T M i=Y.getD i []))=true := by decide +kernel

private theorem div0_block_16 :
    ([16,17] : List ℕ).all (fun i => Nat.blt i 12 || decide
      (prod 0 T M i=Y.getD i []))=true := by decide +kernel

private theorem div0_block_18 :
    ([18,19,20,21] : List ℕ).all (fun i => Nat.blt i 12 || decide
      (prod 0 T M i=Y.getD i []))=true := by decide +kernel

private theorem div0_block_22 :
    ([22,23,24,25,26,27,28,29,30,31,32,33] : List ℕ).all (fun i => Nat.blt i 12 || decide
      (prod 0 T M i=Y.getD i []))=true := by decide +kernel

theorem div0 : check 0 12 Y T M=true := by
  unfold check
  have shape : List.range (max Y.length (T.length+M.length))=
      [0,1,2,3,4,5,6,7,8,9,10,11] ++ [12] ++ [13] ++ [14] ++ [15] ++ [16,17] ++ [18,19,20,21] ++ [22,23,24,25,26,27,28,29,30,31,32,33] := by decide +kernel
  rw [shape]
  simp only [List.all_append,div0_block_0,div0_block_12,div0_block_13,div0_block_14,
    div0_block_15,div0_block_16,div0_block_18,div0_block_22,Bool.true_and]
theorem div1 : check 0 12 M T V=true := by decide +kernel
theorem div2 : check 0 8 T V W=true := by decide +kernel

#print axioms div0
#print axioms div1
#print axioms div2
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
