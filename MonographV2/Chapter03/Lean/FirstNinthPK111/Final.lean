module
public import FirstNinthPK111.Group0036
@[expose] public section
namespace MultiplicationBudget.BReflection.Ninth.Direct111
open MultiplicationBudget.BReflection.Dense
set_option maxHeartbeats 0
set_option maxRecDepth 250000
lemma witness2268 : NodeZeroSound 31 9 512 orig 0x1 := Dense.recover 0x1 784 1 (by decide +kernel) (by decide +kernel) p2268
theorem sys111_reflection_free_ninth_h00_unit_ideal : (1 : MvPolynomial (Fin 9) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 9 (unpackSPoly 512 raw)} :=
  segmented_one_mem_ideal 31 9 512 2048 orig [unpackSPoly 512 1] [(0,1)] witness2268 (by decide +kernel)
#print axioms sys111_reflection_free_ninth_h00_unit_ideal
end MultiplicationBudget.BReflection.Ninth.Direct111
