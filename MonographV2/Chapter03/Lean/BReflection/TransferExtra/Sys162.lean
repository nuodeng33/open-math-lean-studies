module
public import BReflection.TransferExtra.Sys162Part003
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MultiplicationBudget.BReflection.TransferExtra
open MultiplicationBudget.BReflection
def sys162_reflection_free_tenth_g_g030x_targets : List (List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  ([(0, 1)], [(106, 0x1)])]
lemma sys162_reflection_free_tenth_g_g030x_finish : checkFinalTargets 31 7 445 1780 (sys162_reflection_free_tenth_g_g030x_prefix4.map (unpackSPoly 445)) sys162_reflection_free_tenth_g_g030x_targets = true := by decide +kernel
def sys162_reflection_free_tenth_g_g030x_comb : List (ℕ × ℕ) := [(106, 0x1)]
theorem sys162_reflection_free_tenth_g_g030x_unit_ideal : (1 : MvPolynomial (Fin 7) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ sys162_reflection_free_tenth_g_g030x_orig, g = spolyToMvPoly 31 7 (unpackSPoly 445 raw)} :=
  segmented_one_mem_ideal 31 7 445 1780 sys162_reflection_free_tenth_g_g030x_orig (sys162_reflection_free_tenth_g_g030x_prefix4.map (unpackSPoly 445)) sys162_reflection_free_tenth_g_g030x_comb sys162_reflection_free_tenth_g_g030x_zero4 (by exact sys162_reflection_free_tenth_g_g030x_finish)
#print axioms sys162_reflection_free_tenth_g_g030x_unit_ideal

end MultiplicationBudget.BReflection.TransferExtra
