module
public import FirstNinthPK103.Block0016
@[expose] public section
namespace MultiplicationBudget.BReflection.Ninth.Direct103
open MultiplicationBudget.BReflection.Dense
set_option maxHeartbeats 0
set_option maxRecDepth 250000
lemma witness380 : NodeZeroSound 31 8 512 orig 0x1 := Dense.recover 0x1 61 1 (by decide +kernel) (by decide +kernel) p380
theorem sys103_reflection_free_ninth_dh00_unit_ideal : (1 : MvPolynomial (Fin 8) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 8 (unpackSPoly 512 raw)} :=
  segmented_one_mem_ideal 31 8 512 2048 orig [unpackSPoly 512 1] [(0,1)] witness380 (by decide +kernel)
#print axioms sys103_reflection_free_ninth_dh00_unit_ideal
end MultiplicationBudget.BReflection.Ninth.Direct103
