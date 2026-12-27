module
public import FirstNinthPK144.Block0043
@[expose] public section
namespace MultiplicationBudget.BReflection.Ninth.Direct144
open MultiplicationBudget.BReflection.Dense
set_option maxHeartbeats 0
set_option maxRecDepth 250000
lemma witness477 : NodeZeroSound 31 8 512 orig 0x1 := Dense.recover 0x1 118 1 (by decide +kernel) (by decide +kernel) p477
theorem sys144_reflection_free_ninth_xh00_unit_ideal : (1 : MvPolynomial (Fin 8) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 8 (unpackSPoly 512 raw)} :=
  segmented_one_mem_ideal 31 8 512 2048 orig [unpackSPoly 512 1] [(0,1)] witness477 (by decide +kernel)
#print axioms sys144_reflection_free_ninth_xh00_unit_ideal
end MultiplicationBudget.BReflection.Ninth.Direct144
