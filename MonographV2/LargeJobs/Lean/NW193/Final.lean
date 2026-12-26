module
public import NW193.Block0306
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System193
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 250000
lemma witness8682 : NodeZeroSound 31 11 2502 orig 0x10000000000000001 := Packet.recover 0x10000000000000001 3470 1 (by decide +kernel) (by decide +kernel) p8682
theorem sys193_reflection_tenth_complete_affine_ideal_b : (MvPolynomial.X (⟨10, by decide⟩ : Fin 11) : MvPolynomial (Fin 11) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 11 (unpackSPoly 2502 raw)} := by
  have h := segmented_vars_mem_ideal 31 11 2502 10008 orig [unpackSPoly 2502 0x10000000000000001] [([(1125899906842624,1)],[(0,1)])] witness8682 (by decide +kernel) _ (List.mem_singleton.mpr rfl)
  simpa [spolyToMvPoly,mkeyToMvPoly,mkeyToMvPolyAux] using h
#print axioms sys193_reflection_tenth_complete_affine_ideal_b
lemma witness8683 : NodeZeroSound 31 11 2502 orig 0x800000000000001 := Packet.recover 0x800000000000001 3478 1 (by decide +kernel) (by decide +kernel) p8683
theorem sys193_reflection_tenth_complete_affine_ideal_w : (MvPolynomial.X (⟨9, by decide⟩ : Fin 11) : MvPolynomial (Fin 11) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 11 (unpackSPoly 2502 raw)} := by
  have h := segmented_vars_mem_ideal 31 11 2502 10008 orig [unpackSPoly 2502 0x800000000000001] [([(35184372088832,1)],[(0,1)])] witness8683 (by decide +kernel) _ (List.mem_singleton.mpr rfl)
  simpa [spolyToMvPoly,mkeyToMvPoly,mkeyToMvPolyAux] using h
#print axioms sys193_reflection_tenth_complete_affine_ideal_w
lemma witness8684 : NodeZeroSound 31 11 2502 orig 0x40000000000001 := Packet.recover 0x40000000000001 3477 1 (by decide +kernel) (by decide +kernel) p8684
theorem sys193_reflection_tenth_complete_affine_ideal_g : (MvPolynomial.X (⟨8, by decide⟩ : Fin 11) : MvPolynomial (Fin 11) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 11 (unpackSPoly 2502 raw)} := by
  have h := segmented_vars_mem_ideal 31 11 2502 10008 orig [unpackSPoly 2502 0x40000000000001] [([(1099511627776,1)],[(0,1)])] witness8684 (by decide +kernel) _ (List.mem_singleton.mpr rfl)
  simpa [spolyToMvPoly,mkeyToMvPoly,mkeyToMvPolyAux] using h
#print axioms sys193_reflection_tenth_complete_affine_ideal_g
lemma witness8685 : NodeZeroSound 31 11 2502 orig 0x2000000000001 := Packet.recover 0x2000000000001 3473 1 (by decide +kernel) (by decide +kernel) p8685
theorem sys193_reflection_tenth_complete_affine_ideal_r : (MvPolynomial.X (⟨7, by decide⟩ : Fin 11) : MvPolynomial (Fin 11) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 11 (unpackSPoly 2502 raw)} := by
  have h := segmented_vars_mem_ideal 31 11 2502 10008 orig [unpackSPoly 2502 0x2000000000001] [([(34359738368,1)],[(0,1)])] witness8685 (by decide +kernel) _ (List.mem_singleton.mpr rfl)
  simpa [spolyToMvPoly,mkeyToMvPoly,mkeyToMvPolyAux] using h
#print axioms sys193_reflection_tenth_complete_affine_ideal_r
end MultiplicationBudget.BReflection.TransferWide.System193
