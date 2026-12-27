import FirstPeakOcticMidDivideDataCleared

/-! Balanced exact integer convolutions for the upper coefficients
of the monic product. No assumption on the characteristic of the
target algebra beyond its rational scalar action enters the proof. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
open MultiplicationBudget.BReflection.GeometricMass.Peak.Integer
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 85000
open Fast

private theorem part_3_0 :
    ([0,1,2,3,4,5,6,7,8,9,10,11,12] : List ℕ).all (fun i => Nat.blt i 12 || decide
      (times iD3 iQ3 i = iY3.getD i []))=true := by decide +kernel

private theorem part_3_13 :
    ([13] : List ℕ).all (fun i => Nat.blt i 12 || decide
      (times iD3 iQ3 i = iY3.getD i []))=true := by decide +kernel

private theorem part_3_14 :
    ([14,15] : List ℕ).all (fun i => Nat.blt i 12 || decide
      (times iD3 iQ3 i = iY3.getD i []))=true := by decide +kernel

private theorem part_3_16 :
    ([16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33] : List ℕ).all (fun i => Nat.blt i 12 || decide
      (times iD3 iQ3 i = iY3.getD i []))=true := by decide +kernel

theorem exact_3 : checked 12 (max Y.length (D.length+Q.length)) iY3 iD3 iQ3=true := by
  unfold checked
  have shape : List.range (max Y.length (D.length+Q.length))=
      [0,1,2,3,4,5,6,7,8,9,10,11,12] ++ [13] ++ [14,15] ++ [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33] := by decide +kernel
  rw [shape]
  simp only [List.all_append,part_3_0,part_3_13,part_3_14,part_3_16,Bool.true_and]

theorem div3 {A : Type} [CommRing A] [Algebra ℚ A] [Nontrivial A] (x : ℕ → A) :
    poly x Y /ₘ poly x D=poly x Q ∧
    poly x Y %ₘ poly x D=poly x Y-poly x D*poly x Q :=
  Fast.quotient x (by decide) topD (by norm_num : (98304:ℚ)*86973087744≠0)
    denominator_iY3 denominator_iD3 denominator_iQ3
    safe_iD3 safe_iQ3 exact_3

#print axioms exact_3
theorem div4 : check 0 8 Q B H=true := by decide +kernel

#print axioms div3
#print axioms div4
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
