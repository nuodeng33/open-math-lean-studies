module
public import CF249.Block0053
@[expose] public section
namespace MultiplicationBudget.BReflection.System249
open MultiplicationBudget.BReflection.Dense
set_option maxRecDepth 180000
set_option maxHeartbeats 0
lemma witness983 : NodeZeroSound 31 8 2502 orig 0x1 := Dense.recover 0x1 235 1 (by decide +kernel) (by decide +kernel) p983
theorem sys249_reflection_tenth_complete_te0400b_unit_ideal : (1 : MvPolynomial (Fin 8) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 8 (unpackSPoly 2502 raw)} :=
  segmented_one_mem_ideal 31 8 2502 10008 orig [unpackSPoly 2502 1] [(0,1)] witness983 (by decide +kernel)
#print axioms sys249_reflection_tenth_complete_te0400b_unit_ideal
end MultiplicationBudget.BReflection.System249
