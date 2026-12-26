module
public import NW028.Block0042
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System028
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 250000
lemma witness3180 : NodeZeroSound 31 9 2502 orig 0x1 := Packet.recover 0x1 916 1 (by decide +kernel) (by decide +kernel) p3180
theorem sys028_reflection_balanced_complete_nab00_unit_ideal : (1 : MvPolynomial (Fin 9) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 9 (unpackSPoly 2502 raw)} :=
  segmented_one_mem_ideal 31 9 2502 10008 orig [unpackSPoly 2502 1] [(0,1)] witness3180 (by decide +kernel)
#print axioms sys028_reflection_balanced_complete_nab00_unit_ideal
end MultiplicationBudget.BReflection.TransferWide.System028
