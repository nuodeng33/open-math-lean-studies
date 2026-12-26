module
public import NW019Singular.Block0079
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019Singular
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 250000
lemma witness4202 : NodeZeroSound 31 10 2502 orig 0x1 := Packet.recover 0x1 1240 1 (by decide +kernel) (by decide +kernel) p4202
theorem sys019_singular_unit_ideal : (1 : MvPolynomial (Fin 10) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ orig, g = spolyToMvPoly 31 10 (unpackSPoly 2502 raw)} :=
  segmented_one_mem_ideal 31 10 2502 10008 orig [unpackSPoly 2502 1] [(0,1)] witness4202 (by decide +kernel)
#print axioms sys019_singular_unit_ideal

theorem no_solution {A : Type} [CommRing A] [Nontrivial A] (hp : (31:A) = 0)
    (x : ℕ → A) (hx : 11*x 3 + 4*x 0 + 8*x 2 + 8*x 4 + 2*x 1 + 7 = 0)
    (h : ∀ r ∈ orig.take 11, evalSPoly 10 x (unpackSPoly 2502 r) = 0) : False := by
  have splitOrig : orig = orig.take 11 ++ [0x4000000080000000000002000000b00000000000001000008000000000000000800020000000000000000400400000000000000000007] := by decide +kernel
  have last : evalSPoly 10 x (unpackSPoly 2502 0x4000000080000000000002000000b00000000000001000008000000000000000800020000000000000000400400000000000000000007) = 0 := by
    have hraw : unpackSPoly 2502 0x4000000080000000000002000000b00000000000001000008000000000000000800020000000000000000400400000000000000000007 = [(0,7), (1,4), (32,2), (1024,8), (32768,11), (1048576,8)] := by decide +kernel
    rw [hraw]
    norm_num [evalSPoly,evalMKey]
    rw [← hx]; ring
  have hall : ∀ r ∈ orig, evalSPoly 10 x (unpackSPoly 2502 r) = 0 := by
    intro r hr
    rw [splitOrig] at hr
    rcases List.mem_append.mp hr with h₀|h₁
    · exact h r h₀
    · rw [List.mem_singleton.mp h₁]
      exact last
  have e := witness4202 hp x hall (unpackSPoly 2502 1) (List.mem_singleton.mpr rfl)
  have h1 : unpackSPoly 2502 1 = [(0,1)] := by decide +kernel
  rw [h1] at e
  norm_num [evalSPoly,evalMKey] at e

#print axioms no_solution
end MultiplicationBudget.BReflection.TransferWide.System019Singular
