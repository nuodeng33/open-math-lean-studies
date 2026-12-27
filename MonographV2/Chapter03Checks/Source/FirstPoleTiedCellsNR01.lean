import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch07
import BReflection.TransferCerts.Batch08
import BReflection.TransferCerts.Batch09

/-! The specialized rows in region n imply the exact certified equations over every residue extension of characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_nfb01 : Mode := ⟨true,false,false,true⟩
def slot_nfb01 : Fin 11 → Fin (7+2) := ![0,1,2,1,3,4,5,6,1,7,8]

theorem consume_nfb01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nfb01 j) (chartVal x ∘ slot_nfb01)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=12) TransferCerts.sys036_reflection_balanced_complete_nfb01_orig x
  · intro raw hr
    simp only [TransferCerts.sys036_reflection_balanced_complete_nfb01_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_nfb01 (face mode_nfb01 0) x (unpackSPoly 12 0x8000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_nfb01 (face mode_nfb01 1) x (unpackSPoly 12 0x800100001e0000000400000001000000000200000c00000000010040050000000000008002)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_nfb01 (face mode_nfb01 2) x (unpackSPoly 12 0x10000100001e00000004000800010000000003000017000000000208000c0000000002004016000000000108400500000000010080020000000000088002000000000000c016000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_nfb01 (face mode_nfb01 3) x (unpackSPoly 12 0x800100000500000004000000030000000002000002000000000108001600000000010040060000000000084002000000000000801c)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_nfb01 (face mode_nfb01 5) x (unpackSPoly 12 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_nfb01 (face mode_nfb01 6) x (unpackSPoly 12 0x100000000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_nfb01 (face mode_nfb01 7) x (unpackSPoly 12 0x800000001b0000000000080014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_nfb01 (face mode_nfb01 8) x (unpackSPoly 12 0x800000401b000000002000001d000000000000801d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_nfb01 (face mode_nfb01 9) x (unpackSPoly 12 0x10000000401b000000002008001d000000000008801d000000000000c0090000000000000013)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_nfb01 (face mode_nfb01 10) x (unpackSPoly 12 0x100000000009000000800008000900000080000040140000000020000019000000000008401d0000000000008003)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys036_reflection_balanced_complete_nfb01_unit_ideal

theorem reject_nfb01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c3 : y 3=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_nfb01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 2,y 4,y 5,y 6,y 7,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nfb01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · exact c3
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_nfb01 x hz

#print axioms reject_nfb01

def mode_nfr00 : Mode := ⟨true,false,false,false⟩
def slot_nfr00 : Fin 11 → Fin (6+2) := ![0,0,2,1,0,3,4,5,6,7,1]

theorem consume_nfr00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nfr00 j) (chartVal x ∘ slot_nfr00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=15) TransferCerts.sys037_reflection_balanced_complete_nfr00_orig x
  · intro raw hr
    simp only [TransferCerts.sys037_reflection_balanced_complete_nfr00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_nfr00 (face mode_nfr00 1) x (unpackSPoly 15 0x800008001e0000000020000001000000000010000c00000000000840050000000000008002)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_nfr00 (face mode_nfr00 2) x (unpackSPoly 15 0x8001e)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_nfr00 (face mode_nfr00 4) x (unpackSPoly 15 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_nfr00 (face mode_nfr00 5) x (unpackSPoly 15 0x8400000002000000800000c004000000800000000a000000000200001e000000000100801d00000000000100170000000000004009)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_nfr00 (face mode_nfr00 6) x (unpackSPoly 15 0x400000002000000000000c004000000000000000a)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_nfr00 (face mode_nfr00 7) x (unpackSPoly 15 0x800000401b000000000100001d000000000000801d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_nfr00 (face mode_nfr00 8) x (unpackSPoly 15 0x1000000001e000000840000401b000000800200001c0000008001008019000000800001001e000000800000401e000000040100001d000000040000801d0000000002004019000000000100c012000000000100001e00000000000140140000000000008011)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_nfr00 (face mode_nfr00 9) x (unpackSPoly 15 0x8000000009000000040000401b000000000200001c0000000001008019000000000001001e000000000000401e)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_nfr00 (face mode_nfr00 10) x (unpackSPoly 15 0x800100001b000000800000800600000004000000090000000001004019000000000000c00f0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys037_reflection_balanced_complete_nfr00_unit_ideal

theorem reject_nfr00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c3 : y 3=1) (c4 : y 4=0) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_nfr00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 2,y 5,y 6,y 7,y 8,y 9] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nfr00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · exact c3
    · exact c4
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_nfr00 x hz

#print axioms reject_nfr00

def mode_nsb00 : Mode := ⟨true,false,false,false⟩
def slot_nsb00 : Fin 11 → Fin (7+2) := ![0,1,2,0,3,4,5,6,7,1,8]

theorem consume_nsb00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nsb00 j) (chartVal x ∘ slot_nsb00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=18) TransferCerts.sys038_reflection_balanced_complete_nsb00_orig x
  · intro raw hr
    simp only [TransferCerts.sys038_reflection_balanced_complete_nsb00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_nsb00 (face mode_nsb00 1) x (unpackSPoly 18 0x100001e)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_nsb00 (face mode_nsb00 2) x (unpackSPoly 18 0x10000100001e00000004000800010000000003000017000000000208000c0000000002004016000000000108400500000000010080020000000000088002000000000000c016)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_nsb00 (face mode_nsb00 3) x (unpackSPoly 18 0x1000005)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_nsb00 (face mode_nsb00 4) x (unpackSPoly 18 0x100000000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_nsb00 (face mode_nsb00 5) x (unpackSPoly 18 0x8000000002000000000000c004)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_nsb00 (face mode_nsb00 6) x (unpackSPoly 18 0x108000000002000010000000c004000000004008001e000000002008801d000000002000c0090000000000090017000000000001401e000000000000001c)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_nsb00 (face mode_nsb00 7) x (unpackSPoly 18 0x10000000401b000000800000001b000000002008001d000000000008801d000000000000c001)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_nsb00 (face mode_nsb00 8) x (unpackSPoly 18 0x800000401b000000004000001c0000000020008019000000000001001e)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_nsb00 (face mode_nsb00 9) x (unpackSPoly 18 0x10800000401b000010004000001c0000100020008019000010000001001e000000802008001d000000800008801d000000800000c009000000006000001700000000400840190000000040008005000000002008c01200000000200100190000000000094014000000000008001e000000000001800c0000000000004006)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_nsb00 (face mode_nsb00 10) x (unpackSPoly 18 0x10002000001b000010000000800600000080000800090000008000004014000000004000001600000000200840190000000020008009000000000008c00f0000000000010003)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys038_reflection_balanced_complete_nsb00_unit_ideal

theorem reject_nsb00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c3 : y 3=0) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_nsb00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 2,y 4,y 5,y 6,y 7,y 8,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nsb00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · exact c3
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_nsb00 x hz

#print axioms reject_nsb00

end
end MultiplicationBudget.BReflection.Balanced
