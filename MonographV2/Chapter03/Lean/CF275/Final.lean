module
public import CF275.Block0028
@[expose] public section
namespace MultiplicationBudget.BReflection.System275
open MultiplicationBudget.BReflection.Dense
set_option maxRecDepth 180000
set_option maxHeartbeats 0
lemma witness953 : NodeZeroSound 31 10 2502 orig 0x1 := Dense.recover 0x1 188 1 (by decide +kernel) (by decide +kernel) p953
theorem sys275_reflection_tenth_complete_te1000w_r_unit_ideal : (1 : MvPolynomial (Fin 10) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 10 (unpackSPoly 2502 raw)} :=
  segmented_one_mem_ideal 31 10 2502 10008 orig [unpackSPoly 2502 1] [(0,1)] witness953 (by decide +kernel)
#print axioms sys275_reflection_tenth_complete_te1000w_r_unit_ideal
end MultiplicationBudget.BReflection.System275
