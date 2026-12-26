module
public import CF000.Block0015
@[expose] public section
namespace MultiplicationBudget.BReflection.System000
open MultiplicationBudget.BReflection.Dense
set_option maxRecDepth 180000
set_option maxHeartbeats 0
lemma witness407 : NodeZeroSound 31 9 2502 orig 0x1 := Dense.recover 0x1 107 1 (by decide +kernel) (by decide +kernel) p407
theorem sys000_reflection_balanced_complete_ab10_unit_ideal : (1 : MvPolynomial (Fin 9) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 9 (unpackSPoly 2502 raw)} :=
  segmented_one_mem_ideal 31 9 2502 10008 orig [unpackSPoly 2502 1] [(0,1)] witness407 (by decide +kernel)
#print axioms sys000_reflection_balanced_complete_ab10_unit_ideal
end MultiplicationBudget.BReflection.System000
