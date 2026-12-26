module
public import CF151.Block0021
@[expose] public section
namespace MultiplicationBudget.BReflection.System151
open MultiplicationBudget.BReflection.Dense
set_option maxRecDepth 180000
set_option maxHeartbeats 0
lemma witness512 : NodeZeroSound 31 7 2502 orig 0x1 := Dense.recover 0x1 162 1 (by decide +kernel) (by decide +kernel) p512
theorem sys151_reflection_free_tenth_g_g000_unit_ideal : (1 : MvPolynomial (Fin 7) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 7 (unpackSPoly 2502 raw)} :=
  segmented_one_mem_ideal 31 7 2502 10008 orig [unpackSPoly 2502 1] [(0,1)] witness512 (by decide +kernel)
#print axioms sys151_reflection_free_tenth_g_g000_unit_ideal
end MultiplicationBudget.BReflection.System151
