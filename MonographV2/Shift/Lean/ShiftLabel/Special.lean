import ShiftLabel.Cross
import ShiftLabel.Coeff

namespace MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 120000

open Polynomial

def specialization (i : ℕ) : ℚ :=
  if i = 16 ∨ i = 25 ∨ i = 32 ∨ i = 33 then 2
  else if i = 19 ∨ i = 38 then 1
  else if i = 39 then -1 else 0

theorem value0 : cv specialization 0 = -1 := by decide +kernel
theorem value1 : cv specialization 1 = 1 := by decide +kernel
theorem value2 : cv specialization 2 = -2 := by decide +kernel
theorem value3 : cv specialization 3 = -1 := by decide +kernel
theorem value4 : cv specialization 4 = -1 := by decide +kernel
theorem value5 : cv specialization 5 = 0 := by decide +kernel
theorem value6 : cv specialization 6 = 0 := by decide +kernel
theorem value7 : cv specialization 7 = 0 := by decide +kernel
theorem value8 : cv specialization 8 = 0 := by decide +kernel
theorem value9 : cv specialization 9 = 0 := by decide +kernel
theorem value10 : cv specialization 10 = -1 := by decide +kernel
theorem value11 : cv specialization 11 = 24 := by decide +kernel
theorem value12 : cv specialization 12 = -16 := by decide +kernel
theorem value13 : cv specialization 13 = 1 := by decide +kernel
theorem value14 : cv specialization 14 = 0 := by decide +kernel
theorem value15 : cv specialization 15 = 0 := by decide +kernel
theorem value16 : cv specialization 16 = 0 := by decide +kernel
theorem value17 : cv specialization 17 = 2 := by decide +kernel
theorem value18 : cv specialization 18 = -4 := by decide +kernel
theorem value19 : cv specialization 19 = -2 := by decide +kernel
theorem value20 : cv specialization 20 = 6 := by decide +kernel
theorem value21 : cv specialization 21 = -1 := by decide +kernel
theorem value22 : cv specialization 22 = 0 := by decide +kernel
theorem value23 : cv specialization 23 = -40 := by decide +kernel
theorem value24 : cv specialization 24 = 56 := by decide +kernel
theorem value25 : cv specialization 25 = 0 := by decide +kernel
theorem value26 : cv specialization 26 = 16 := by decide +kernel
theorem value27 : cv specialization 27 = -16 := by decide +kernel
theorem value28 : cv specialization 28 = -2 := by decide +kernel
theorem value29 : cv specialization 29 = 3 := by decide +kernel
theorem value30 : cv specialization 30 = 0 := by decide +kernel
theorem value31 : cv specialization 31 = -32 := by decide +kernel
theorem value32 : cv specialization 32 = 0 := by decide +kernel
theorem value33 : cv specialization 33 = 0 := by decide +kernel
theorem value34 : cv specialization 34 = 0 := by decide +kernel
theorem value35 : cv specialization 35 = 0 := by decide +kernel
theorem value36 : cv specialization 36 = 7/2 := by decide +kernel
theorem value37 : cv specialization 37 = -7/2 := by decide +kernel

theorem special_cross : cross (cv specialization) = published (X : ℚ[X]) := by
  simp only [cross,q30,q31,q70,q71,line,det,published,
    value0, value1, value2, value3, value4, value5, value6, value7,
    value8, value9, value10, value11, value12, value13, value14, value15,
    value16, value17, value18, value19, value20, value21, value22, value23,
    value24, value25, value26, value27, value28, value29, value30, value31,
    value32, value33, value34, value35, value36, value37]
  simp only [neg_div,_root_.map_neg,_root_.map_zero,_root_.map_one,map_ofNat,
    _root_.map_mul,_root_.map_sub]
  ring

#print axioms special_cross

end
end MultiplicationBudget.Ch3Shift
