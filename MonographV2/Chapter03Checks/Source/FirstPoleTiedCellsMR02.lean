import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch07
import BReflection.TransferCerts.Batch02

/-! The specialized rows in region m imply the exact certified equations over every residue extension of characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_mr00 : Mode := ⟨false,false,false,false⟩
def slot_mr00 : Fin 11 → Fin (7+2) := ![0,0,2,3,0,4,5,6,7,8,1]

theorem consume_mr00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_mr00 j) (chartVal x ∘ slot_mr00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=16) TransferCerts.sys026_reflection_balanced_complete_mr00_orig x
  · intro raw hr
    simp only [TransferCerts.sys026_reflection_balanced_complete_mr00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_mr00 (face mode_mr00 1) x (unpackSPoly 16 0x10000100001e0000000400080001000000000208000c00000000010840050000000000088002)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_mr00 (face mode_mr00 2) x (unpackSPoly 16 0x100001e)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_mr00 (face mode_mr00 4) x (unpackSPoly 16 0x100000000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_mr00 (face mode_mr00 5) x (unpackSPoly 16 0x108000000002000010000010000a000010000000c004000000004008001e000000002008801d000000000018400900000000000900170000000000000001)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_mr00 (face mode_mr00 6) x (unpackSPoly 16 0x8000000002000000000010000a000000000000c004)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_mr00 (face mode_mr00 7) x (unpackSPoly 16 0x10000000401b000000002008001d000000000008801d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_mr00 (face mode_mr00 8) x (unpackSPoly 16 0x20000008001e000010800000401b000010004000001c0000100020008019000010000010401e000010000001001e000000802008001d000000800008801d0000000040084019000000002018001e000000002008c01200000000001880110000000000094014000000000000401d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_mr00 (face mode_mr00 9) x (unpackSPoly 16 0x100000080009000000800000401b000000004000001c0000000020008019000000000010401e000000000001001e)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_mr00 (face mode_mr00 10) x (unpackSPoly 16 0x10002000001b0000100000008006000000800008000900000000200840190000000000180017000000000008c00f)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys026_reflection_balanced_complete_mr00_unit_ideal

theorem reject_mr00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c4 : y 4=0) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_mr00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 2,y 3,y 5,y 6,y 7,y 8,y 9] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_mr00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · rfl
    · exact c4
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_mr00 x hz

#print axioms reject_mr00

def mode_mr10 : Mode := ⟨false,false,true,false⟩
def slot_mr10 : Fin 11 → Fin (6+2) := ![0,0,2,3,0,4,5,1,6,7,1]

theorem consume_mr10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_mr10 j) (chartVal x ∘ slot_mr10)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=16) TransferCerts.sys027_reflection_balanced_complete_mr10_orig x
  · intro raw hr
    simp only [TransferCerts.sys027_reflection_balanced_complete_mr10_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_mr10 (face mode_mr10 1) x (unpackSPoly 16 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_mr10 (face mode_mr10 4) x (unpackSPoly 16 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_mr10 (face mode_mr10 5) x (unpackSPoly 16 0x8400000002000000800010000a000000800000c004000000004008001e000000002008801d000000000018400900000000000900170000000000000001)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_mr10 (face mode_mr10 6) x (unpackSPoly 16 0x400000002000000000010000a000000000000c004)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_mr10 (face mode_mr10 7) x (unpackSPoly 16 0x800000401b000000002008001d000000000008801d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_mr10 (face mode_mr10 8) x (unpackSPoly 16 0x1000008001e000000840000401b000000804000001c0000008020008019000000800010401e000000800001001e000000042008001d000000040008801d0000000040084019000000002018001e000000002008c01200000000001880110000000000094014000000000000401d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_mr10 (face mode_mr10 9) x (unpackSPoly 16 0x8000080009000000040000401b000000004000001c0000000020008019000000000010401e000000000001001e)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_mr10 (face mode_mr10 10) x (unpackSPoly 16 0x802000001b0000008000008006000000040008000900000000200840190000000000180017000000000008c00f)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys027_reflection_balanced_complete_mr10_unit_ideal

theorem reject_mr10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c4 : y 4=0) (c7 : y 7=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_mr10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 2,y 3,y 5,y 6,y 8,y 9] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_mr10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · rfl
    · exact c4
    · rfl
    · rfl
    · exact c7
    · rfl
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_mr10 x hz

#print axioms reject_mr10

end
end MultiplicationBudget.BReflection.Balanced
