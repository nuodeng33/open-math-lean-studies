module
public import BReflection.TransferSoundness
@[expose] public section

-- BReflection.TransferExtra.Sys085
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MultiplicationBudget.BReflection.TransferExtra
open MultiplicationBudget.BReflection
/-- Exact pinned original system `85/reflection_balanced_complete/qtfb00`. -/
def sys085_reflection_balanced_complete_qtfb00_orig : List ℕ := [0x400b, 0x80001, 0x84001, 0x80003, 0x4200000020000000000004014, 0x21000002000000000000001e, 0x401000002000000000000401e, 0x40000001d000000002100001b000000002000401d00000000010040140000000000000019, 0x2000001c000000000100001d, 0x40000001c000000000100401d0000000000000017, 0x42000001b0000000401000009000000002100400900000000200000160000000001000019]
def sys085_reflection_balanced_complete_qtfb00_steps : List (ℕ × List (ℕ × ℕ)) := [
  (0x200000110000000001000001, [(8, 0xf)]),
  (0x4001, [(0, 0x11)]),
  (0x400000010000000000000015, [(5, 0xa), (11, 0x2000000b)]),
  (0x400000001000000000000000d, [(9, 0xa), (11, 0x4014), (12, 0x20000001)]),
  (0x1, [(7, 0x13), (11, 0x2000000e0000000000004017), (12, 0x20000013), (13, 0xa), (14, 0x7)])]
def sys085_reflection_balanced_complete_qtfb00_targets : List (List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  ([(0, 1)], [(15, 0x1)])]
lemma sys085_reflection_balanced_complete_qtfb00_cert : checkSystemDAG 31 5 7 sys085_reflection_balanced_complete_qtfb00_orig sys085_reflection_balanced_complete_qtfb00_steps sys085_reflection_balanced_complete_qtfb00_targets = true := by decide +kernel
def sys085_reflection_balanced_complete_qtfb00_comb : List (ℕ × ℕ) := [(15, 0x1)]
theorem sys085_reflection_balanced_complete_qtfb00_unit_ideal : (1 : MvPolynomial (Fin 5) (ZMod 31)) ∈
    Ideal.span {g | ∃ raw ∈ sys085_reflection_balanced_complete_qtfb00_orig, g = spolyToMvPoly 31 5 (unpackSPoly 7 raw)} :=
  systemDAG_one_mem_ideal 31 5 7 sys085_reflection_balanced_complete_qtfb00_orig sys085_reflection_balanced_complete_qtfb00_steps sys085_reflection_balanced_complete_qtfb00_comb (by exact sys085_reflection_balanced_complete_qtfb00_cert)
#print axioms sys085_reflection_balanced_complete_qtfb00_unit_ideal
end MultiplicationBudget.BReflection.TransferExtra
