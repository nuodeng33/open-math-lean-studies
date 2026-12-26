module
public import NW177.Block0023
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System177
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 250000
lemma witness1367 : NodeZeroSound 10007 11 2502 orig 0x4001 := Packet.recover 0x4001 434 1 (by decide +kernel) (by decide +kernel) p1367
theorem sys177_reflection_octic_rank_psq0_ideal_a : (MvPolynomial.X (⟨0, by decide⟩ : Fin 11) : MvPolynomial (Fin 11) (ZMod 10007)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 10007 11 (unpackSPoly 2502 raw)} := by
  have h := segmented_vars_mem_ideal 10007 11 2502 10008 orig [unpackSPoly 2502 0x4001] [([(1,1)],[(0,1)])] witness1367 (by decide +kernel) _ (List.mem_singleton.mpr rfl)
  simpa [spolyToMvPoly,mkeyToMvPoly,mkeyToMvPolyAux] using h
#print axioms sys177_reflection_octic_rank_psq0_ideal_a
lemma witness1368 : NodeZeroSound 10007 11 2502 orig 0x80001 := Packet.recover 0x80001 435 1 (by decide +kernel) (by decide +kernel) p1368
theorem sys177_reflection_octic_rank_psq0_ideal_f : (MvPolynomial.X (⟨1, by decide⟩ : Fin 11) : MvPolynomial (Fin 11) (ZMod 10007)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 10007 11 (unpackSPoly 2502 raw)} := by
  have h := segmented_vars_mem_ideal 10007 11 2502 10008 orig [unpackSPoly 2502 0x80001] [([(32,1)],[(0,1)])] witness1368 (by decide +kernel) _ (List.mem_singleton.mpr rfl)
  simpa [spolyToMvPoly,mkeyToMvPoly,mkeyToMvPolyAux] using h
#print axioms sys177_reflection_octic_rank_psq0_ideal_f
lemma witness1369 : NodeZeroSound 10007 11 2502 orig 0x2000000000001 := Packet.recover 0x2000000000001 442 1 (by decide +kernel) (by decide +kernel) p1369
theorem sys177_reflection_octic_rank_psq0_ideal_s : (MvPolynomial.X (⟨7, by decide⟩ : Fin 11) : MvPolynomial (Fin 11) (ZMod 10007)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 10007 11 (unpackSPoly 2502 raw)} := by
  have h := segmented_vars_mem_ideal 10007 11 2502 10008 orig [unpackSPoly 2502 0x2000000000001] [([(34359738368,1)],[(0,1)])] witness1369 (by decide +kernel) _ (List.mem_singleton.mpr rfl)
  simpa [spolyToMvPoly,mkeyToMvPoly,mkeyToMvPolyAux] using h
#print axioms sys177_reflection_octic_rank_psq0_ideal_s
lemma witness1370 : NodeZeroSound 10007 11 2502 orig 0x800000000000001 := Packet.recover 0x800000000000001 439 1 (by decide +kernel) (by decide +kernel) p1370
theorem sys177_reflection_octic_rank_psq0_ideal_n : (MvPolynomial.X (⟨9, by decide⟩ : Fin 11) : MvPolynomial (Fin 11) (ZMod 10007)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 10007 11 (unpackSPoly 2502 raw)} := by
  have h := segmented_vars_mem_ideal 10007 11 2502 10008 orig [unpackSPoly 2502 0x800000000000001] [([(35184372088832,1)],[(0,1)])] witness1370 (by decide +kernel) _ (List.mem_singleton.mpr rfl)
  simpa [spolyToMvPoly,mkeyToMvPoly,mkeyToMvPolyAux] using h
#print axioms sys177_reflection_octic_rank_psq0_ideal_n
lemma witness1371 : NodeZeroSound 10007 11 2502 orig 0x10000000000000001 := Packet.recover 0x10000000000000001 429 1 (by decide +kernel) (by decide +kernel) p1371
theorem sys177_reflection_octic_rank_psq0_ideal_m : (MvPolynomial.X (⟨10, by decide⟩ : Fin 11) : MvPolynomial (Fin 11) (ZMod 10007)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 10007 11 (unpackSPoly 2502 raw)} := by
  have h := segmented_vars_mem_ideal 10007 11 2502 10008 orig [unpackSPoly 2502 0x10000000000000001] [([(1125899906842624,1)],[(0,1)])] witness1371 (by decide +kernel) _ (List.mem_singleton.mpr rfl)
  simpa [spolyToMvPoly,mkeyToMvPoly,mkeyToMvPolyAux] using h
#print axioms sys177_reflection_octic_rank_psq0_ideal_m
end MultiplicationBudget.BReflection.TransferWide.System177
