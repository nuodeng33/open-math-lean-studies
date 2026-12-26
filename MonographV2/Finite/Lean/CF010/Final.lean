module
public import CF010.Block0019
@[expose] public section
namespace MultiplicationBudget.BReflection.System010
open MultiplicationBudget.BReflection.Dense
set_option maxRecDepth 180000
set_option maxHeartbeats 0
lemma witness479 : NodeZeroSound 31 7 2502 orig 0x1 := Dense.recover 0x1 177 1 (by decide +kernel) (by decide +kernel) p479
theorem sys010_reflection_balanced_complete_bsc_unit_ideal : (1 : MvPolynomial (Fin 7) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 7 (unpackSPoly 2502 raw)} :=
  segmented_one_mem_ideal 31 7 2502 10008 orig [unpackSPoly 2502 1] [(0,1)] witness479 (by decide +kernel)
#print axioms sys010_reflection_balanced_complete_bsc_unit_ideal
end MultiplicationBudget.BReflection.System010
