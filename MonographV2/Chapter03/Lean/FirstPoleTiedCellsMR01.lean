import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch06
import BReflection.TransferCerts.Batch10

/-! The specialized rows in region m imply the exact certified equations over every residue extension of characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_mg00 : Mode := ⟨false,false,false,false⟩
def slot_mg00 : Fin 11 → Fin (8+2) := ![0,0,2,3,1,4,5,6,7,8,9]

theorem consume_mg00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_mg00 j) (chartVal x ∘ slot_mg00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=35) TransferCerts.sys024_reflection_balanced_complete_mg00_orig x
  · intro raw hr
    simp only [TransferCerts.sys024_reflection_balanced_complete_mg00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_mg00 (face mode_mg00 0) x (unpackSPoly 35 0x8000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_mg00 (face mode_mg00 1) x (unpackSPoly 35 0x10000100001e0000000400080001000000000208000c000000000108400500000000000880020000000000000015)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_mg00 (face mode_mg00 2) x (unpackSPoly 35 0x200000100001e0000000400000001000000000200000c00000000010040050000000000008002)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_mg00 (face mode_mg00 3) x (unpackSPoly 35 0x10800160000000000084002)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_mg00 (face mode_mg00 4) x (unpackSPoly 35 0x2100000000002000000002008001400000000000880140000000000000008)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_mg00 (face mode_mg00 5) x (unpackSPoly 35 0x40000000000010000108000000002000010000010000a000010000000c004000000004008001e000000002008801d000000002000000a00000000001840090000000000090017000000000000800a)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_mg00 (face mode_mg00 6) x (unpackSPoly 35 0x2008000000002000200000010000a000200000000c0040000100000080014000000004000001e000000002000801d000000000010401b0000000000010017)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_mg00 (face mode_mg00 7) x (unpackSPoly 35 0x210000000401b000200002008001d000200000008801d000200000000000a000010002000001d000010000000801d0000008000080014000000002008401b000000000018000a000000000008c0060000000000004011)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_mg00 (face mode_mg00 8) x (unpackSPoly 35 0x400000000401d000200002000001d000200000000801d000020000008001e000010800000401b000010004000001c0000100020008019000010000010401e000010000001001e000000802008001d000000800008801d000000800000000a0000000040084019000000002018001e000000002008c012000000002000401d0000000000188011000000000010000f0000000000094014000000000000c003)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_mg00 (face mode_mg00 9) x (unpackSPoly 35 0x2100000080009000200800000401b000200004000001c0002000020008019000200000010401e000200000001001e000020000000001e000010000008401d000000802000001d000000800000801d0000000040004019000000002010000e000000002000c012000000000010800600000000000800170000000000014014)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_mg00 (face mode_mg00 10) x (unpackSPoly 35 0x4000000000014000210002000001b0002100000008006000200800008000900020000200840190002000000180017000200000008c00f000200000000401e000010800000000900001000200040190000100000100007000010000000c00f000000800008401d0000000020088019000000000018401e0000000000090018000000000000800a)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys024_reflection_balanced_complete_mg00_unit_ideal

theorem reject_mg00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c4 : y 4=1)
    (hz : ∀ j,evalTerms (face mode_mg00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 8 then (![y 2,y 3,y 5,y 6,y 7,y 8,y 9,y 10] : Fin 8 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_mg00 := by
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
    · rfl
  rw [he] at hz
  exact consume_mg00 x hz

#print axioms reject_mg00

def mode_mg01 : Mode := ⟨false,false,false,true⟩
def slot_mg01 : Fin 11 → Fin (7+2) := ![0,0,2,3,1,4,5,6,1,7,8]

theorem consume_mg01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_mg01 j) (chartVal x ∘ slot_mg01)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=8) TransferCerts.sys025_reflection_balanced_complete_mg01_orig x
  · intro raw hr
    simp only [TransferCerts.sys025_reflection_balanced_complete_mg01_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_mg01 (face mode_mg01 0) x (unpackSPoly 8 0x8000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_mg01 (face mode_mg01 1) x (unpackSPoly 8 0x800100001e0000000400080001000000000208000c000000000108400500000000000880020000000000000015)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_mg01 (face mode_mg01 2) x (unpackSPoly 8 0x10000100001e0000000400000001000000000200000c00000000010040050000000000008002)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_mg01 (face mode_mg01 3) x (unpackSPoly 8 0x10800160000000000084002)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_mg01 (face mode_mg01 5) x (unpackSPoly 8 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_mg01 (face mode_mg01 6) x (unpackSPoly 8 0x100000000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_mg01 (face mode_mg01 7) x (unpackSPoly 8 0x80014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_mg01 (face mode_mg01 8) x (unpackSPoly 8 0x800000401b000000002008001d000000000008801d000000000000000a)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_mg01 (face mode_mg01 9) x (unpackSPoly 8 0x10000000401b000000002000001d000000000000801d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_mg01 (face mode_mg01 10) x (unpackSPoly 8 0x1000000800090000008000000009000000000008401d)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys025_reflection_balanced_complete_mg01_unit_ideal

theorem reject_mg01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c4 : y 4=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_mg01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 2,y 3,y 5,y 6,y 7,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_mg01 := by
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
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_mg01 x hz

#print axioms reject_mg01

end
end MultiplicationBudget.BReflection.Balanced
