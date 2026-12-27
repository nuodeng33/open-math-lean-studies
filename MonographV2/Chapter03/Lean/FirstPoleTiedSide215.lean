module
public import BReflection.TransferSoundness
@[expose] public section

-- BReflection.TransferExtra.Sys215
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MultiplicationBudget.BReflection.TransferExtra
open MultiplicationBudget.BReflection
/-- Exact pinned original system `215/reflection_tenth_complete/r1t`. -/
def sys215_reflection_tenth_complete_r1t_orig : List ℕ := [0x100001e0000000000080002, 0x84002000000000000001e, 0x110001b00000000010000160000000000004002, 0x1080016000000000000001d, 0x8001c000000000000401d, 0x10800080000000001004016000000000000001c, 0x110000d000000000008001b0000000000004009]
def sys215_reflection_tenth_complete_r1t_steps : List (ℕ × List (ℕ × ℕ)) := [
  (0x100000f0000000000080001, [(0, 0x10)]),
  (0x10000180000000000004001, [(4, 0xf), (7, 0xe)]),
  (0x2000001000000000000001c, [(3, 0x11), (7, 0x100001d)]),
  (0x1, [(5, 0x1a), (7, 0x1000009), (8, 0x1000011), (9, 0xf)])]
def sys215_reflection_tenth_complete_r1t_targets : List (List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  ([(0, 1)], [(10, 0x1)])]
lemma sys215_reflection_tenth_complete_r1t_cert : checkSystemDAG 31 3 5 sys215_reflection_tenth_complete_r1t_orig sys215_reflection_tenth_complete_r1t_steps sys215_reflection_tenth_complete_r1t_targets = true := by decide +kernel
def sys215_reflection_tenth_complete_r1t_comb : List (ℕ × ℕ) := [(10, 0x1)]
theorem sys215_reflection_tenth_complete_r1t_unit_ideal : (1 : MvPolynomial (Fin 3) (ZMod 31)) ∈
    Ideal.span {g | ∃ raw ∈ sys215_reflection_tenth_complete_r1t_orig, g = spolyToMvPoly 31 3 (unpackSPoly 5 raw)} :=
  systemDAG_one_mem_ideal 31 3 5 sys215_reflection_tenth_complete_r1t_orig sys215_reflection_tenth_complete_r1t_steps sys215_reflection_tenth_complete_r1t_comb (by exact sys215_reflection_tenth_complete_r1t_cert)
#print axioms sys215_reflection_tenth_complete_r1t_unit_ideal
end MultiplicationBudget.BReflection.TransferExtra
