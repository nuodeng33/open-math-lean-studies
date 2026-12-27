module
public import NW252.Block0051
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System252
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 250000
lemma witness4609 : NodeZeroSound 31 9 2502 orig 0x1 := Packet.recover 0x1 1029 1 (by decide +kernel) (by decide +kernel) p4609
theorem sys252_reflection_tenth_complete_te0400w_unit_ideal : (1 : MvPolynomial (Fin 9) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 9 (unpackSPoly 2502 raw)} :=
  segmented_one_mem_ideal 31 9 2502 10008 orig [unpackSPoly 2502 1] [(0,1)] witness4609 (by decide +kernel)
#print axioms sys252_reflection_tenth_complete_te0400w_unit_ideal
end MultiplicationBudget.BReflection.TransferWide.System252
