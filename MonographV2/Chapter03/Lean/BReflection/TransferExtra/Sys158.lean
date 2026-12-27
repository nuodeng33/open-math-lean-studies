module
public import BReflection.TransferExtra.Sys158Part003
public import BReflection.TransferChunkSoundness
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MultiplicationBudget.BReflection.TransferExtra
open MultiplicationBudget.BReflection
def sys158_reflection_free_tenth_g_g030d_targets : List (List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  ([(0, 1)], [(114, 0x1)])]
lemma sys158_reflection_free_tenth_g_g030d_finish : checkFinalTargets 31 7 419 1676 (sys158_reflection_free_tenth_g_g030d_prefix4.map (unpackSPoly 419)) sys158_reflection_free_tenth_g_g030d_targets = true := by decide +kernel
lemma sys158_reflection_free_tenth_g_g030d_zero0 : SegmentZeroSound 31 7 419 sys158_reflection_free_tenth_g_g030d_orig (sys158_reflection_free_tenth_g_g030d_prefix0.map (unpackSPoly 419)) := segmented_init 31 7 419 sys158_reflection_free_tenth_g_g030d_orig
lemma sys158_reflection_free_tenth_g_g030d_zero1 : SegmentZeroSound 31 7 419 sys158_reflection_free_tenth_g_g030d_orig (sys158_reflection_free_tenth_g_g030d_prefix1.map (unpackSPoly 419)) :=
  segmented_step 31 7 419 1676 sys158_reflection_free_tenth_g_g030d_orig _ _ sys158_reflection_free_tenth_g_g030d_step0 sys158_reflection_free_tenth_g_g030d_zero0 sys158_reflection_free_tenth_g_g030d_check0
lemma sys158_reflection_free_tenth_g_g030d_zero2 : SegmentZeroSound 31 7 419 sys158_reflection_free_tenth_g_g030d_orig (sys158_reflection_free_tenth_g_g030d_prefix2.map (unpackSPoly 419)) :=
  segmented_step 31 7 419 1676 sys158_reflection_free_tenth_g_g030d_orig _ _ sys158_reflection_free_tenth_g_g030d_step1 sys158_reflection_free_tenth_g_g030d_zero1 sys158_reflection_free_tenth_g_g030d_check1
lemma sys158_reflection_free_tenth_g_g030d_zero3 : SegmentZeroSound 31 7 419 sys158_reflection_free_tenth_g_g030d_orig (sys158_reflection_free_tenth_g_g030d_prefix3.map (unpackSPoly 419)) :=
  segmented_step 31 7 419 1676 sys158_reflection_free_tenth_g_g030d_orig _ _ sys158_reflection_free_tenth_g_g030d_step2 sys158_reflection_free_tenth_g_g030d_zero2 sys158_reflection_free_tenth_g_g030d_check2
lemma sys158_reflection_free_tenth_g_g030d_zero4 : SegmentZeroSound 31 7 419 sys158_reflection_free_tenth_g_g030d_orig (sys158_reflection_free_tenth_g_g030d_prefix4.map (unpackSPoly 419)) :=
  segmented_step 31 7 419 1676 sys158_reflection_free_tenth_g_g030d_orig _ _ sys158_reflection_free_tenth_g_g030d_step3 sys158_reflection_free_tenth_g_g030d_zero3 sys158_reflection_free_tenth_g_g030d_check3
def sys158_reflection_free_tenth_g_g030d_comb : List (ℕ × ℕ) := [(114, 0x1)]
theorem sys158_reflection_free_tenth_g_g030d_unit_ideal : (1 : MvPolynomial (Fin 7) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ sys158_reflection_free_tenth_g_g030d_orig, g = spolyToMvPoly 31 7 (unpackSPoly 419 raw)} :=
  segmented_one_mem_ideal 31 7 419 1676 sys158_reflection_free_tenth_g_g030d_orig (sys158_reflection_free_tenth_g_g030d_prefix4.map (unpackSPoly 419)) sys158_reflection_free_tenth_g_g030d_comb sys158_reflection_free_tenth_g_g030d_zero4 (by exact sys158_reflection_free_tenth_g_g030d_finish)
#print axioms sys158_reflection_free_tenth_g_g030d_unit_ideal

end MultiplicationBudget.BReflection.TransferExtra
