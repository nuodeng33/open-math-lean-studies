module
public import CF236.Block0024
@[expose] public section
namespace MultiplicationBudget.BReflection.System236
open MultiplicationBudget.BReflection.Dense
set_option maxRecDepth 180000
set_option maxHeartbeats 0
lemma witness574 : NodeZeroSound 31 9 2502 orig 0x1 := Dense.recover 0x1 84 1 (by decide +kernel) (by decide +kernel) p574
theorem sys236_reflection_tenth_complete_te0300b_t_unit_ideal : (1 : MvPolynomial (Fin 9) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 9 (unpackSPoly 2502 raw)} :=
  segmented_one_mem_ideal 31 9 2502 10008 orig [unpackSPoly 2502 1] [(0,1)] witness574 (by decide +kernel)
#print axioms sys236_reflection_tenth_complete_te0300b_t_unit_ideal
end MultiplicationBudget.BReflection.System236
