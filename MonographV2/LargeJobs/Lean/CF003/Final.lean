module
public import CF003.Block0075
@[expose] public section
namespace MultiplicationBudget.BReflection.System003
open MultiplicationBudget.BReflection.Dense
set_option maxRecDepth 180000
set_option maxHeartbeats 0
lemma witness1442 : NodeZeroSound 31 10 2502 orig 0x1 := Dense.recover 0x1 227 1 (by decide +kernel) (by decide +kernel) p1442
theorem sys003_reflection_balanced_complete_au00r_unit_ideal : (1 : MvPolynomial (Fin 10) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 10 (unpackSPoly 2502 raw)} :=
  segmented_one_mem_ideal 31 10 2502 10008 orig [unpackSPoly 2502 1] [(0,1)] witness1442 (by decide +kernel)
#print axioms sys003_reflection_balanced_complete_au00r_unit_ideal
end MultiplicationBudget.BReflection.System003
