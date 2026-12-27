import FirstPeakOcticMidSectionDataCleared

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

private theorem part_0_0 :
    ([0,1,2,3,4,5,6,7,8,9,10,11,12] : List ℕ).all (fun i => Nat.blt i 12 || decide
      (times iT0 iM0 i = iY0.getD i []))=true := by decide +kernel

private theorem part_0_13 :
    ([13] : List ℕ).all (fun i => Nat.blt i 12 || decide
      (times iT0 iM0 i = iY0.getD i []))=true := by decide +kernel

private theorem part_0_14 :
    ([14,15,16] : List ℕ).all (fun i => Nat.blt i 12 || decide
      (times iT0 iM0 i = iY0.getD i []))=true := by decide +kernel

private theorem part_0_17 :
    ([17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33] : List ℕ).all (fun i => Nat.blt i 12 || decide
      (times iT0 iM0 i = iY0.getD i []))=true := by decide +kernel

theorem exact_0 : checked 12 (max Y.length (T.length+M.length)) iY0 iT0 iM0=true := by
  unfold checked
  have shape : List.range (max Y.length (T.length+M.length))=
      [0,1,2,3,4,5,6,7,8,9,10,11,12] ++ [13] ++ [14,15,16] ++ [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33] := by decide +kernel
  rw [shape]
  simp only [List.all_append,part_0_0,part_0_13,part_0_14,part_0_17,Bool.true_and]

theorem div0 {A : Type} [CommRing A] [Algebra ℚ A] [Nontrivial A] (x : ℕ → A) :
    poly x Y /ₘ poly x T=poly x M ∧
    poly x Y %ₘ poly x T=poly x Y-poly x T*poly x M :=
  Fast.quotient x (by decide) topT (by norm_num : (98304:ℚ)*86973087744≠0)
    denominator_iY0 denominator_iT0 denominator_iM0
    safe_iT0 safe_iM0 exact_0

#print axioms exact_0
theorem div1 : check 0 12 M T V=true := by decide +kernel
theorem div2 : check 0 8 T V W=true := by decide +kernel

#print axioms div0
#print axioms div1
#print axioms div2
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
