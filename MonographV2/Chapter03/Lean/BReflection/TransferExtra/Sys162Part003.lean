module
public import BReflection.TransferExtra.Sys162Part002
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MultiplicationBudget.BReflection.TransferExtra
open MultiplicationBudget.BReflection
def sys162_reflection_free_tenth_g_g030x_step3 : List (ℕ × List (ℕ × ℕ)) := [
  (0x1, [(98, 0x2), (99, 0x8), (100, 0x19), (101, 0x1b), (102, 0x11), (103, 0x1a), (104, 0xd), (105, 0x10000000001d0000000000000013)])]
def sys162_reflection_free_tenth_g_g030x_prefix4 : List ℕ := sys162_reflection_free_tenth_g_g030x_prefix3 ++ [0x1]
lemma sys162_reflection_free_tenth_g_g030x_check3 : runDAGSteps 31 7 445 1780 (sys162_reflection_free_tenth_g_g030x_prefix3.map (unpackSPoly 445)) sys162_reflection_free_tenth_g_g030x_step3 = some (sys162_reflection_free_tenth_g_g030x_prefix4.map (unpackSPoly 445)) := by decide +kernel
lemma sys162_reflection_free_tenth_g_g030x_zero4 : SegmentZeroSound 31 7 445 sys162_reflection_free_tenth_g_g030x_orig (sys162_reflection_free_tenth_g_g030x_prefix4.map (unpackSPoly 445)) :=
  segmented_step 31 7 445 1780 sys162_reflection_free_tenth_g_g030x_orig _ _ sys162_reflection_free_tenth_g_g030x_step3 sys162_reflection_free_tenth_g_g030x_zero3 sys162_reflection_free_tenth_g_g030x_check3

end MultiplicationBudget.BReflection.TransferExtra
